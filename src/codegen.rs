//! Native code generation for verified pure modules.
//!
//! User functions become machine code emitted by Cranelift. A small Rust
//! runtime, embedded in the compiler as source, supplies exact integers,
//! command-line parsing and output, and is linked with the generated object.
use super::*;
use cranelift_codegen::Context;
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::types::I64;
use cranelift_codegen::ir::{
    AbiParam, Block, Function, InstBuilder, MemFlagsData, TrapCode, UserFuncName, Value,
};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext, Variable};
use cranelift_module::{FuncId, Linkage, Module as _, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};
use std::collections::BTreeMap as Map;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering as AtomicOrdering};

const SMALL_MIN: i64 = -(1 << 62);
const SMALL_MAX: i64 = (1 << 62) - 1;

fn encode_small(value: i64) -> u64 {
    ((value as u64) << 1) | 1
}

struct Runtime {
    neg: FuncId,
    add: FuncId,
    sub: FuncId,
    mul: FuncId,
    div: FuncId,
    rem: FuncId,
    eq: FuncId,
    ne: FuncId,
    lt: FuncId,
    le: FuncId,
    gt: FuncId,
    ge: FuncId,
    array_len: FuncId,
    array_get: FuncId,
    array_set: FuncId,
    fail: FuncId,
}

fn declare_runtime(module: &mut ObjectModule) -> R<Runtime> {
    let unary = ["axiom_neg", "axiom_array_len"];
    let binary = [
        "axiom_add",
        "axiom_sub",
        "axiom_mul",
        "axiom_div",
        "axiom_rem",
        "axiom_eq_i",
        "axiom_ne_i",
        "axiom_lt",
        "axiom_le",
        "axiom_gt",
        "axiom_ge",
        "axiom_array_get",
    ];
    let mut ids: Map<String, FuncId> = Map::new();
    for name in unary {
        let mut sig = module.make_signature();
        sig.params.push(AbiParam::new(I64));
        sig.returns.push(AbiParam::new(I64));
        ids.insert(
            name.into(),
            module
                .declare_function(name, Linkage::Import, &sig)
                .map_err(|e| format!("codegen: {e}"))?,
        );
    }
    for name in binary {
        let mut sig = module.make_signature();
        sig.params.push(AbiParam::new(I64));
        sig.params.push(AbiParam::new(I64));
        sig.returns.push(AbiParam::new(I64));
        ids.insert(
            name.into(),
            module
                .declare_function(name, Linkage::Import, &sig)
                .map_err(|e| format!("codegen: {e}"))?,
        );
    }
    let mut array_set_sig = module.make_signature();
    array_set_sig.params.push(AbiParam::new(I64));
    array_set_sig.params.push(AbiParam::new(I64));
    array_set_sig.params.push(AbiParam::new(I64));
    array_set_sig.returns.push(AbiParam::new(I64));
    let array_set = module
        .declare_function("axiom_array_set", Linkage::Import, &array_set_sig)
        .map_err(|e| format!("codegen: {e}"))?;
    let mut fail_sig = module.make_signature();
    fail_sig.returns.push(AbiParam::new(I64));
    let fail = module
        .declare_function("axiom_fail", Linkage::Import, &fail_sig)
        .map_err(|e| format!("codegen: {e}"))?;
    Ok(Runtime {
        neg: ids["axiom_neg"],
        add: ids["axiom_add"],
        sub: ids["axiom_sub"],
        mul: ids["axiom_mul"],
        div: ids["axiom_div"],
        rem: ids["axiom_rem"],
        eq: ids["axiom_eq_i"],
        ne: ids["axiom_ne_i"],
        lt: ids["axiom_lt"],
        le: ids["axiom_le"],
        gt: ids["axiom_gt"],
        ge: ids["axiom_ge"],
        array_len: ids["axiom_array_len"],
        array_get: ids["axiom_array_get"],
        array_set,
        fail,
    })
}

fn truthy(b: &mut FunctionBuilder, value: Value) -> Value {
    let zero = b.ins().iconst(I64, 0);
    b.ins().icmp(IntCC::NotEqual, value, zero)
}

struct Cg<'a> {
    module: &'a mut ObjectModule,
    rt: &'a Runtime,
    func_ids: &'a Map<String, FuncId>,
    func_bool: &'a Map<String, bool>,
    array_bool: &'a Map<String, bool>,
}

fn array_bool_map(args: &[(String, Ty)]) -> Map<String, bool> {
    args.iter()
        .filter_map(|(name, ty)| match ty {
            Ty::Array(elem) => Some((name.clone(), elem.boolean())),
            _ => None,
        })
        .collect()
}

impl Cg<'_> {
    fn call_rt(&mut self, b: &mut FunctionBuilder, id: FuncId, args: &[Value]) -> Value {
        let fref = self.module.declare_func_in_func(id, b.func);
        let call = b.ins().call(fref, args);
        b.inst_results(call)[0]
    }

    fn call_func(&mut self, b: &mut FunctionBuilder, id: FuncId, args: &[Value]) -> Value {
        let fref = self.module.declare_func_in_func(id, b.func);
        let call = b.ins().call(fref, args);
        b.inst_results(call)[0]
    }

    fn literal(&mut self, b: &mut FunctionBuilder, n: &N) -> Value {
        let text = n.to_string();
        if let Ok(v) = text.parse::<i64>()
            && (SMALL_MIN..=SMALL_MAX).contains(&v)
        {
            return b.ins().iconst(I64, encode_small(v) as i64);
        }
        let (neg, digits) = match text.strip_prefix('-') {
            Some(rest) => (true, rest),
            None => (false, text.as_str()),
        };
        let mut chunks = vec![];
        let bytes = digits.as_bytes();
        let mut end = bytes.len();
        while end > 0 {
            let start = end.saturating_sub(9);
            let chunk = digits[start..end].parse::<i64>().unwrap();
            chunks.push(chunk);
            end = start;
        }
        let mut acc = b.ins().iconst(I64, encode_small(0) as i64);
        let base = b.ins().iconst(I64, encode_small(1_000_000_000) as i64);
        for chunk in chunks.iter().rev() {
            acc = self.call_rt(b, self.rt.mul, &[acc, base]);
            let part = b.ins().iconst(I64, encode_small(*chunk) as i64);
            acc = self.call_rt(b, self.rt.add, &[acc, part]);
        }
        if neg {
            acc = self.call_rt(b, self.rt.neg, &[acc]);
        }
        acc
    }

    fn bool_expr(&self, x: &E, types: &Map<String, bool>) -> bool {
        match x.0.as_str() {
            "true" | "false" => true,
            "neg" => false,
            "not" => true,
            "and" | "or" | "guard" => true,
            "==" | "!=" | "<" | "<=" | ">" | ">=" => true,
            "forall_b" | "exists_b" => true,
            "index" => x.1.first().is_some_and(|a| {
                a.1.is_empty() && self.array_bool.get(&a.0).copied().unwrap_or(false)
            }),
            "if" => self.bool_expr(&x.1[1], types),
            op if op.starts_with('@') => self.func_bool.get(&op[1..]).copied().unwrap_or(false),
            op if x.1.is_empty() => {
                if op.parse::<N>().is_ok() {
                    false
                } else {
                    types.get(op).copied().unwrap_or(false)
                }
            }
            _ => false,
        }
    }

    fn emit(
        &mut self,
        b: &mut FunctionBuilder,
        x: &E,
        vals: &Map<String, Value>,
        types: &Map<String, bool>,
    ) -> R<Value> {
        let op = x.0.as_str();
        if op == "true" {
            return Ok(b.ins().iconst(I64, 1));
        }
        if op == "false" {
            return Ok(b.ins().iconst(I64, 0));
        }
        if x.1.is_empty() {
            if let Ok(n) = op.parse::<N>() {
                return Ok(self.literal(b, &n));
            }
            return vals
                .get(op)
                .copied()
                .ok_or_else(|| format!("codegen: unknown value {op}").into());
        }
        if op == "@length" {
            if x.1.len() != 1 {
                return Err("codegen: length expects one argument".into());
            }
            let array = self.emit(b, &x.1[0], vals, types)?;
            return Ok(self.call_rt(b, self.rt.array_len, &[array]));
        }
        if op == "@old" {
            return Err("codegen: old is not executable".into());
        }
        if let Some(name) = op.strip_prefix('@') {
            let args =
                x.1.iter()
                    .map(|a| self.emit(b, a, vals, types))
                    .collect::<R<Vec<_>>>()?;
            let id = *self
                .func_ids
                .get(name)
                .ok_or_else(|| format!("codegen: unknown function {name}"))?;
            let fref = self.module.declare_func_in_func(id, b.func);
            let call = b.ins().call(fref, &args);
            return Ok(b.inst_results(call)[0]);
        }
        match op {
            "index" => {
                if x.1.len() != 2 {
                    return Err("codegen: index expects two arguments".into());
                }
                let array = self.emit(b, &x.1[0], vals, types)?;
                let index = self.emit(b, &x.1[1], vals, types)?;
                Ok(self.call_rt(b, self.rt.array_get, &[array, index]))
            }
            "forall_b" | "exists_b" => {
                if x.1.len() != 4 || !x.1[0].1.is_empty() {
                    return Err("codegen: malformed quantifier".into());
                }
                let var = x.1[0].0.clone();
                let lower = self.emit(b, &x.1[1], vals, types)?;
                let upper = self.emit(b, &x.1[2], vals, types)?;
                let head = b.create_block();
                let cur = b.append_block_param(head, I64);
                let body_block = b.create_block();
                let end_true = b.create_block();
                let end_false = b.create_block();
                let done = b.create_block();
                b.append_block_param(done, I64);
                b.ins().jump(head, &[lower.into()]);
                b.switch_to_block(head);
                let in_range = self.call_rt(b, self.rt.le, &[cur, upper]);
                let in_range = truthy(b, in_range);
                if op == "forall_b" {
                    b.ins().brif(in_range, body_block, &[], end_true, &[]);
                } else {
                    b.ins().brif(in_range, body_block, &[], end_false, &[]);
                }
                b.switch_to_block(body_block);
                let mut inner_vals = vals.clone();
                inner_vals.insert(var, cur);
                let holds = self.emit(b, &x.1[3], &inner_vals, types)?;
                let holds = truthy(b, holds);
                let cont = b.create_block();
                if op == "forall_b" {
                    b.ins().brif(holds, cont, &[], end_false, &[]);
                } else {
                    b.ins().brif(holds, end_true, &[], cont, &[]);
                }
                b.switch_to_block(cont);
                let one = b.ins().iconst(I64, encode_small(1) as i64);
                let next = self.call_rt(b, self.rt.add, &[cur, one]);
                b.ins().jump(head, &[next.into()]);
                b.switch_to_block(end_true);
                let t = b.ins().iconst(I64, 1);
                b.ins().jump(done, &[t.into()]);
                b.switch_to_block(end_false);
                let f = b.ins().iconst(I64, 0);
                b.ins().jump(done, &[f.into()]);
                b.switch_to_block(done);
                Ok(b.block_params(done)[0])
            }
            "not" => {
                let a = self.emit(b, &x.1[0], vals, types)?;
                let one = b.ins().iconst(I64, 1);
                Ok(b.ins().bxor(a, one))
            }
            "neg" => {
                let a = self.emit(b, &x.1[0], vals, types)?;
                Ok(self.call_rt(b, self.rt.neg, &[a]))
            }
            "if" => {
                let c = self.emit(b, &x.1[0], vals, types)?;
                let then_block = b.create_block();
                let else_block = b.create_block();
                let merge = b.create_block();
                b.append_block_param(merge, I64);
                let cond = truthy(b, c);
                b.ins().brif(cond, then_block, &[], else_block, &[]);
                b.switch_to_block(then_block);
                let tv = self.emit(b, &x.1[1], vals, types)?;
                b.ins().jump(merge, &[tv.into()]);
                b.switch_to_block(else_block);
                let ev = self.emit(b, &x.1[2], vals, types)?;
                b.ins().jump(merge, &[ev.into()]);
                b.switch_to_block(merge);
                Ok(b.block_params(merge)[0])
            }
            "and" => {
                let a = self.emit(b, &x.1[0], vals, types)?;
                let rhs = b.create_block();
                let done = b.create_block();
                b.append_block_param(done, I64);
                let cond = truthy(b, a);
                b.ins().brif(cond, rhs, &[], done, &[a.into()]);
                b.switch_to_block(rhs);
                let bv = self.emit(b, &x.1[1], vals, types)?;
                b.ins().jump(done, &[bv.into()]);
                b.switch_to_block(done);
                Ok(b.block_params(done)[0])
            }
            "or" => {
                let a = self.emit(b, &x.1[0], vals, types)?;
                let rhs = b.create_block();
                let done = b.create_block();
                b.append_block_param(done, I64);
                let cond = truthy(b, a);
                let one = b.ins().iconst(I64, 1);
                b.ins().brif(cond, done, &[one.into()], rhs, &[]);
                b.switch_to_block(rhs);
                let bv = self.emit(b, &x.1[1], vals, types)?;
                b.ins().jump(done, &[bv.into()]);
                b.switch_to_block(done);
                Ok(b.block_params(done)[0])
            }
            "==" | "!=" if self.bool_expr(&x.1[0], types) => {
                let a = self.emit(b, &x.1[0], vals, types)?;
                let c = self.emit(b, &x.1[1], vals, types)?;
                let cc = if op == "==" {
                    IntCC::Equal
                } else {
                    IntCC::NotEqual
                };
                let flag = b.ins().icmp(cc, a, c);
                Ok(b.ins().uextend(I64, flag))
            }
            "+" | "-" | "*" | "/" | "%" | "==" | "!=" | "<" | "<=" | ">" | ">=" => {
                let a = self.emit(b, &x.1[0], vals, types)?;
                let c = self.emit(b, &x.1[1], vals, types)?;
                let id = match op {
                    "+" => self.rt.add,
                    "-" => self.rt.sub,
                    "*" => self.rt.mul,
                    "/" => self.rt.div,
                    "%" => self.rt.rem,
                    "==" => self.rt.eq,
                    "!=" => self.rt.ne,
                    "<" => self.rt.lt,
                    "<=" => self.rt.le,
                    ">" => self.rt.gt,
                    ">=" => self.rt.ge,
                    _ => unreachable!(),
                };
                Ok(self.call_rt(b, id, &[a, c]))
            }
            _ => Err(format!("codegen: unsupported expression {op}").into()),
        }
    }
}

fn define_function(
    module: &mut ObjectModule,
    rt: &Runtime,
    func_ids: &Map<String, FuncId>,
    func_bool: &Map<String, bool>,
    f: &Fun,
    id: FuncId,
) -> R<()> {
    let mut sig = module.make_signature();
    for _ in &f.args {
        sig.params.push(AbiParam::new(I64));
    }
    sig.returns.push(AbiParam::new(I64));
    let mut ctx = Context::new();
    ctx.func = Function::with_name_signature(UserFuncName::user(0, id.as_u32()), sig);
    let mut fbc = FunctionBuilderContext::new();
    {
        let mut b = FunctionBuilder::new(&mut ctx.func, &mut fbc);
        let entry = b.create_block();
        b.append_block_params_for_function_params(entry);
        b.switch_to_block(entry);
        let params = b.block_params(entry).to_vec();
        let mut vals = Map::new();
        let mut types = Map::new();
        for ((name, ty), value) in f.args.iter().zip(params) {
            vals.insert(name.clone(), value);
            types.insert(name.clone(), ty.boolean());
        }
        let body = f.body.as_ref().ok_or("codegen: missing verified body")?;
        let array_bool = array_bool_map(&f.args);
        let value = {
            let mut cg = Cg {
                module,
                rt,
                func_ids,
                func_bool,
                array_bool: &array_bool,
            };
            cg.emit(&mut b, body, &vals, &types)?
        };
        b.ins().return_(&[value]);
        let cfg = cg_target_config(module);
        b.seal_all_blocks();
        b.finalize(cfg);
    }
    module
        .define_function(id, &mut ctx)
        .map_err(|e| format!("codegen: {e}"))?;
    Ok(())
}

fn cg_target_config(module: &ObjectModule) -> cranelift_codegen::isa::TargetFrontendConfig {
    module.target_config()
}

fn define_entry(
    module: &mut ObjectModule,
    rt: &Runtime,
    func_ids: &Map<String, FuncId>,
    func_bool: &Map<String, bool>,
    f: &Fun,
    target_id: FuncId,
    entry_id: FuncId,
) -> R<()> {
    let mut sig = module.make_signature();
    sig.params.push(AbiParam::new(I64));
    sig.params.push(AbiParam::new(I64));
    sig.returns.push(AbiParam::new(I64));
    let mut ctx = Context::new();
    ctx.func = Function::with_name_signature(UserFuncName::user(0, entry_id.as_u32()), sig);
    let mem = MemFlagsData::trusted();
    let mut fbc = FunctionBuilderContext::new();
    {
        let mut b = FunctionBuilder::new(&mut ctx.func, &mut fbc);
        let entry = b.create_block();
        b.append_block_params_for_function_params(entry);
        b.switch_to_block(entry);
        let params = b.block_params(entry).to_vec();
        let args_ptr = params[0];
        let out_ptr = params[1];
        let mut vals = Map::new();
        let mut types = Map::new();
        for (i, (name, ty)) in f.args.iter().enumerate() {
            let value = b.ins().load(I64, mem, args_ptr, (i * 8) as i32);
            vals.insert(name.clone(), value);
            types.insert(name.clone(), ty.boolean());
        }
        let array_bool = array_bool_map(&f.args);
        let mut domain_ok = b.ins().iconst(I64, 1);
        {
            let mut cg = Cg {
                module,
                rt,
                func_ids,
                func_bool,
                array_bool: &array_bool,
            };
            for (name, ty) in &f.args {
                if let Ty::Int(lower, upper) = ty {
                    let value = vals[name];
                    if let Some(bound) = lower {
                        let bound = cg.literal(&mut b, bound);
                        let check = cg.call_rt(&mut b, rt.ge, &[value, bound]);
                        domain_ok = b.ins().band(domain_ok, check);
                    }
                    if let Some(bound) = upper {
                        let bound = cg.literal(&mut b, bound);
                        let check = cg.call_rt(&mut b, rt.le, &[value, bound]);
                        domain_ok = b.ins().band(domain_ok, check);
                    }
                }
            }
            let domain_cond = truthy(&mut b, domain_ok);
            let domain_fail = b.create_block();
            let precheck = b.create_block();
            b.ins().brif(domain_cond, precheck, &[], domain_fail, &[]);
            b.switch_to_block(domain_fail);
            let two = b.ins().iconst(I64, 2);
            b.ins().return_(&[two]);
            b.switch_to_block(precheck);
            let pre = cg.emit(&mut b, &f.p, &vals, &types)?;
            let pre_cond = truthy(&mut b, pre);
            let pre_fail = b.create_block();
            let call_block = b.create_block();
            b.ins().brif(pre_cond, call_block, &[], pre_fail, &[]);
            b.switch_to_block(pre_fail);
            let three = b.ins().iconst(I64, 3);
            b.ins().return_(&[three]);
            b.switch_to_block(call_block);
            let args: Vec<Value> = f.args.iter().map(|(name, _)| vals[name]).collect();
            let fref = module.declare_func_in_func(target_id, b.func);
            let call = b.ins().call(fref, &args);
            let result = b.inst_results(call)[0];
            b.ins().store(mem, result, out_ptr, 0);
            let zero = b.ins().iconst(I64, 0);
            b.ins().return_(&[zero]);
        }
        let cfg = cg_target_config(module);
        b.seal_all_blocks();
        b.finalize(cfg);
    }
    module
        .define_function(entry_id, &mut ctx)
        .map_err(|e| format!("codegen: {e}"))?;
    Ok(())
}

fn snapshot(b: &mut FunctionBuilder, vars: &Map<String, Variable>) -> Map<String, Value> {
    let mut vals = Map::new();
    for (name, var) in vars {
        vals.insert(name.clone(), b.use_var(*var));
    }
    vals
}

fn emit_proc_stmts(
    b: &mut FunctionBuilder,
    cg: &mut Cg,
    stmts: &[Stmt],
    vars: &mut Map<String, Variable>,
    types: &Map<String, bool>,
    loops: &mut Vec<(Block, Block)>,
) -> R<bool> {
    let mut terminated = false;
    for stmt in stmts {
        if terminated {
            break;
        }
        match stmt {
            Stmt::Let { name, init, .. } => {
                let vals = snapshot(b, vars);
                let value = cg.emit(b, init, &vals, types)?;
                let var = b.declare_var(I64);
                b.def_var(var, value);
                vars.insert(name.clone(), var);
            }
            Stmt::Assign { name, value } => {
                let vals = snapshot(b, vars);
                let value = cg.emit(b, value, &vals, types)?;
                let var = *vars
                    .get(name)
                    .ok_or_else(|| format!("codegen: unknown variable {name}"))?;
                b.def_var(var, value);
            }
            Stmt::IndexAssign {
                array,
                index,
                value,
            } => {
                let vals = snapshot(b, vars);
                let ptr = *vals
                    .get(array)
                    .ok_or_else(|| format!("codegen: unknown array {array}"))?;
                let idx = cg.emit(b, index, &vals, types)?;
                let val = cg.emit(b, value, &vals, types)?;
                let _ = cg.call_rt(b, cg.rt.array_set, &[ptr, idx, val]);
            }
            Stmt::Assert(cond) => {
                let vals = snapshot(b, vars);
                let value = cg.emit(b, cond, &vals, types)?;
                let ok_block = b.create_block();
                let fail_block = b.create_block();
                let cond = truthy(b, value);
                b.ins().brif(cond, ok_block, &[], fail_block, &[]);
                b.switch_to_block(fail_block);
                let _ = cg.call_rt(b, cg.rt.fail, &[]);
                let zero = b.ins().iconst(I64, 0);
                b.ins().return_(&[zero]);
                b.switch_to_block(ok_block);
            }
            Stmt::Return(value) => {
                let result = if let Some(value) = value {
                    let vals = snapshot(b, vars);
                    cg.emit(b, value, &vals, types)?
                } else {
                    b.ins().iconst(I64, 0)
                };
                b.ins().return_(&[result]);
                terminated = true;
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
            } => {
                let vals = snapshot(b, vars);
                let c = cg.emit(b, cond, &vals, types)?;
                let then_block = b.create_block();
                let else_block = b.create_block();
                let merge_block = b.create_block();
                let cond = truthy(b, c);
                b.ins().brif(cond, then_block, &[], else_block, &[]);
                b.switch_to_block(then_block);
                let mut then_vars = vars.clone();
                let then_term = emit_proc_stmts(b, cg, then_body, &mut then_vars, types, loops)?;
                if !then_term {
                    b.ins().jump(merge_block, &[]);
                }
                b.switch_to_block(else_block);
                let mut else_vars = vars.clone();
                let else_term = emit_proc_stmts(b, cg, else_body, &mut else_vars, types, loops)?;
                if !else_term {
                    b.ins().jump(merge_block, &[]);
                }
                b.switch_to_block(merge_block);
                if then_term && else_term {
                    b.ins().trap(TrapCode::unwrap_user(1));
                    terminated = true;
                }
            }
            Stmt::While { cond, body, .. } => {
                let header = b.create_block();
                let body_block = b.create_block();
                let exit = b.create_block();
                b.ins().jump(header, &[]);
                b.switch_to_block(header);
                let vals = snapshot(b, vars);
                let c = cg.emit(b, cond, &vals, types)?;
                let cond = truthy(b, c);
                b.ins().brif(cond, body_block, &[], exit, &[]);
                b.switch_to_block(body_block);
                let mut body_vars = vars.clone();
                loops.push((header, exit));
                let body_term = emit_proc_stmts(b, cg, body, &mut body_vars, types, loops)?;
                loops.pop();
                if !body_term {
                    b.ins().jump(header, &[]);
                }
                b.switch_to_block(exit);
            }
            Stmt::Block(body) => {
                let mut block_vars = vars.clone();
                let block_term = emit_proc_stmts(b, cg, body, &mut block_vars, types, loops)?;
                if block_term {
                    terminated = true;
                }
            }
            Stmt::Break => {
                let (_, exit) = *loops.last().ok_or("codegen: break outside loop")?;
                b.ins().jump(exit, &[]);
                terminated = true;
            }
            Stmt::Continue => {
                let (header, _) = *loops.last().ok_or("codegen: continue outside loop")?;
                b.ins().jump(header, &[]);
                terminated = true;
            }
            Stmt::Call { proc, args, mode } => {
                let vals = snapshot(b, vars);
                let arg_vals = args
                    .iter()
                    .map(|a| cg.emit(b, a, &vals, types))
                    .collect::<R<Vec<_>>>()?;
                let id = *cg
                    .func_ids
                    .get(proc)
                    .ok_or_else(|| format!("codegen: unknown procedure {proc}"))?;
                let result = cg.call_func(b, id, &arg_vals);
                match mode {
                    CallMode::Discard => {}
                    CallMode::Bind { name, .. } => {
                        let var = b.declare_var(I64);
                        b.def_var(var, result);
                        vars.insert(name.clone(), var);
                    }
                    CallMode::Assign { name } => {
                        let var = *vars
                            .get(name)
                            .ok_or_else(|| format!("codegen: unknown variable {name}"))?;
                        b.def_var(var, result);
                    }
                }
            }
        }
    }
    Ok(terminated)
}

fn define_proc_function(
    module: &mut ObjectModule,
    rt: &Runtime,
    func_ids: &Map<String, FuncId>,
    func_bool: &Map<String, bool>,
    p: &Proc,
    id: FuncId,
) -> R<()> {
    let mut sig = module.make_signature();
    for _ in &p.args {
        sig.params.push(AbiParam::new(I64));
    }
    sig.returns.push(AbiParam::new(I64));
    let mut ctx = Context::new();
    ctx.func = Function::with_name_signature(UserFuncName::user(0, id.as_u32()), sig);
    let mut fbc = FunctionBuilderContext::new();
    {
        let mut b = FunctionBuilder::new(&mut ctx.func, &mut fbc);
        let entry = b.create_block();
        b.append_block_params_for_function_params(entry);
        b.switch_to_block(entry);
        let params = b.block_params(entry).to_vec();
        let mut vars = Map::new();
        let mut types = Map::new();
        for ((name, ty), value) in p.args.iter().zip(params) {
            let var = b.declare_var(I64);
            b.def_var(var, value);
            vars.insert(name.clone(), var);
            types.insert(name.clone(), ty.boolean());
        }
        let array_bool = array_bool_map(&p.args);
        let terminated = {
            let mut cg = Cg {
                module,
                rt,
                func_ids,
                func_bool,
                array_bool: &array_bool,
            };
            let mut loops = vec![];
            emit_proc_stmts(&mut b, &mut cg, &p.body, &mut vars, &types, &mut loops)?
        };
        if !terminated {
            let zero = b.ins().iconst(I64, 0);
            b.ins().return_(&[zero]);
        }
        let cfg = cg_target_config(module);
        b.seal_all_blocks();
        b.finalize(cfg);
    }
    module
        .define_function(id, &mut ctx)
        .map_err(|e| format!("codegen: {e}"))?;
    Ok(())
}

fn param_kind(ty: &Ty) -> u8 {
    match ty {
        Ty::Bool => 1,
        Ty::Int(..) => 0,
        Ty::Array(elem) if elem.boolean() => 3,
        Ty::Array(_) => 2,
    }
}

fn result_kind(ty: Option<&Ty>) -> u8 {
    match ty {
        None => 2,
        Some(Ty::Bool) => 1,
        Some(Ty::Int(..)) => 0,
        Some(Ty::Array(_)) => 2,
    }
}

fn define_proc_entry(
    module: &mut ObjectModule,
    rt: &Runtime,
    func_ids: &Map<String, FuncId>,
    func_bool: &Map<String, bool>,
    p: &Proc,
    target_id: FuncId,
    entry_id: FuncId,
) -> R<()> {
    let mut sig = module.make_signature();
    sig.params.push(AbiParam::new(I64));
    sig.params.push(AbiParam::new(I64));
    sig.returns.push(AbiParam::new(I64));
    let mut ctx = Context::new();
    ctx.func = Function::with_name_signature(UserFuncName::user(0, entry_id.as_u32()), sig);
    let mem = MemFlagsData::trusted();
    let mut fbc = FunctionBuilderContext::new();
    {
        let mut b = FunctionBuilder::new(&mut ctx.func, &mut fbc);
        let entry = b.create_block();
        b.append_block_params_for_function_params(entry);
        b.switch_to_block(entry);
        let params = b.block_params(entry).to_vec();
        let args_ptr = params[0];
        let out_ptr = params[1];
        let mut vals = Map::new();
        let mut types = Map::new();
        for (i, (name, ty)) in p.args.iter().enumerate() {
            let value = b.ins().load(I64, mem, args_ptr, (i * 8) as i32);
            vals.insert(name.clone(), value);
            types.insert(name.clone(), ty.boolean());
        }
        let array_bool = array_bool_map(&p.args);
        let mut domain_ok = b.ins().iconst(I64, 1);
        {
            let mut cg = Cg {
                module,
                rt,
                func_ids,
                func_bool,
                array_bool: &array_bool,
            };
            for (name, ty) in &p.args {
                if let Ty::Int(lower, upper) = ty {
                    let value = vals[name];
                    if let Some(bound) = lower {
                        let bound = cg.literal(&mut b, bound);
                        let check = cg.call_rt(&mut b, rt.ge, &[value, bound]);
                        domain_ok = b.ins().band(domain_ok, check);
                    }
                    if let Some(bound) = upper {
                        let bound = cg.literal(&mut b, bound);
                        let check = cg.call_rt(&mut b, rt.le, &[value, bound]);
                        domain_ok = b.ins().band(domain_ok, check);
                    }
                }
            }
            let domain_cond = truthy(&mut b, domain_ok);
            let domain_fail = b.create_block();
            let precheck = b.create_block();
            b.ins().brif(domain_cond, precheck, &[], domain_fail, &[]);
            b.switch_to_block(domain_fail);
            let two = b.ins().iconst(I64, 2);
            b.ins().return_(&[two]);
            b.switch_to_block(precheck);
            let pre = cg.emit(&mut b, &p.p, &vals, &types)?;
            let pre_cond = truthy(&mut b, pre);
            let pre_fail = b.create_block();
            let call_block = b.create_block();
            b.ins().brif(pre_cond, call_block, &[], pre_fail, &[]);
            b.switch_to_block(pre_fail);
            let three = b.ins().iconst(I64, 3);
            b.ins().return_(&[three]);
            b.switch_to_block(call_block);
            let args: Vec<Value> = p.args.iter().map(|(name, _)| vals[name]).collect();
            let fref = module.declare_func_in_func(target_id, b.func);
            let call = b.ins().call(fref, &args);
            let result = b.inst_results(call)[0];
            if p.out.is_some() {
                b.ins().store(mem, result, out_ptr, 0);
            }
            let zero = b.ins().iconst(I64, 0);
            b.ins().return_(&[zero]);
        }
        let cfg = cg_target_config(module);
        b.seal_all_blocks();
        b.finalize(cfg);
    }
    module
        .define_function(entry_id, &mut ctx)
        .map_err(|e| format!("codegen: {e}"))?;
    Ok(())
}

struct EntryMeta {
    param_kinds: Vec<u8>,
    param_bounds: Vec<(String, String)>,
    result_kind: u8,
}

#[derive(Clone, Copy)]
enum EntryTarget<'a> {
    Fun(&'a Fun),
    Proc(&'a Proc),
}

impl EntryTarget<'_> {
    fn name(&self) -> &str {
        match self {
            Self::Fun(f) => &f.name,
            Self::Proc(p) => &p.name,
        }
    }
    fn args(&self) -> &[(String, Ty)] {
        match self {
            Self::Fun(f) => &f.args,
            Self::Proc(p) => &p.args,
        }
    }
    fn out(&self) -> Option<&Ty> {
        match self {
            Self::Fun(f) => Some(&f.out),
            Self::Proc(p) => p.out.as_ref(),
        }
    }
}

fn emit_object(module_src: &Module, entry: EntryTarget<'_>) -> R<(Vec<u8>, EntryMeta)> {
    let isa_builder = cranelift_native::builder_with_options(false)
        .map_err(|e| format!("codegen: unsupported native target: {e}"))?;
    let isa = isa_builder
        .finish(cranelift_codegen::settings::Flags::new(
            cranelift_codegen::settings::builder(),
        ))
        .map_err(|e| format!("codegen: target configuration failed: {e}"))?;
    let mut module = ObjectModule::new(
        ObjectBuilder::new(isa, "axiom_native", default_libcall_names())
            .map_err(|e| format!("codegen: {e}"))?,
    );
    let rt = declare_runtime(&mut module)?;
    let mut func_ids = Map::new();
    let mut func_bool = Map::new();
    for (i, f) in module_src.funs.iter().enumerate() {
        let mut sig = module.make_signature();
        for _ in &f.args {
            sig.params.push(AbiParam::new(I64));
        }
        sig.returns.push(AbiParam::new(I64));
        let name = format!("axiom_user_{i}_{}", f.name);
        let id = module
            .declare_function(&name, Linkage::Local, &sig)
            .map_err(|e| format!("codegen: {e}"))?;
        func_ids.insert(f.name.clone(), id);
        func_bool.insert(f.name.clone(), f.out.boolean());
    }
    for (i, p) in module_src.procs.iter().enumerate() {
        let mut sig = module.make_signature();
        for _ in &p.args {
            sig.params.push(AbiParam::new(I64));
        }
        sig.returns.push(AbiParam::new(I64));
        let name = format!("axiom_proc_{i}_{}", p.name);
        let id = module
            .declare_function(&name, Linkage::Local, &sig)
            .map_err(|e| format!("codegen: {e}"))?;
        func_ids.insert(p.name.clone(), id);
    }
    let mut entry_sig = module.make_signature();
    entry_sig.params.push(AbiParam::new(I64));
    entry_sig.params.push(AbiParam::new(I64));
    entry_sig.returns.push(AbiParam::new(I64));
    let entry_id = module
        .declare_function("axiom_entry", Linkage::Export, &entry_sig)
        .map_err(|e| format!("codegen: {e}"))?;
    for f in &module_src.funs {
        define_function(
            &mut module,
            &rt,
            &func_ids,
            &func_bool,
            f,
            func_ids[&f.name],
        )?;
    }
    for p in &module_src.procs {
        define_proc_function(
            &mut module,
            &rt,
            &func_ids,
            &func_bool,
            p,
            func_ids[&p.name],
        )?;
    }
    match entry {
        EntryTarget::Fun(f) => define_entry(
            &mut module,
            &rt,
            &func_ids,
            &func_bool,
            f,
            func_ids[&f.name],
            entry_id,
        )?,
        EntryTarget::Proc(p) => define_proc_entry(
            &mut module,
            &rt,
            &func_ids,
            &func_bool,
            p,
            func_ids[&p.name],
            entry_id,
        )?,
    }
    let meta = EntryMeta {
        param_kinds: entry.args().iter().map(|(_, ty)| param_kind(ty)).collect(),
        param_bounds: entry
            .args()
            .iter()
            .map(|(_, ty)| match ty {
                Ty::Array(elem) => match elem.as_ref() {
                    Ty::Int(l, h) => (
                        l.as_ref().map(ToString::to_string).unwrap_or_default(),
                        h.as_ref().map(ToString::to_string).unwrap_or_default(),
                    ),
                    _ => (String::new(), String::new()),
                },
                _ => (String::new(), String::new()),
            })
            .collect(),
        result_kind: result_kind(entry.out()),
    };
    let product = module.finish();
    let bytes = product
        .emit()
        .map_err(|e| format!("codegen: object emission failed: {e}"))?;
    Ok((bytes, meta))
}

static BUILD_COUNTER: AtomicU64 = AtomicU64::new(0);

pub(super) fn compile(module: &Module, out: &str) -> R<String> {
    let mut entries = vec![];
    for f in &module.funs {
        if f.entry {
            entries.push(EntryTarget::Fun(f));
        }
    }
    for p in &module.procs {
        if p.entry {
            entries.push(EntryTarget::Proc(p));
        }
    }
    let entry = match entries.as_slice() {
        [entry] => *entry,
        [] => {
            return Err("module has no entry function; mark one with entry fn".into());
        }
        _ => return Err("multiple entry functions".into()),
    };
    let entry_name = entry.name().to_string();
    let (object, meta) = emit_object(module, entry)?;
    let unique = format!(
        "{}-{}",
        std::process::id(),
        BUILD_COUNTER.fetch_add(1, AtomicOrdering::Relaxed)
    );
    let dir = std::env::temp_dir().join(format!("axiom-build-{unique}"));
    std::fs::create_dir_all(&dir).map_err(|e| format!("cannot create build directory: {e}"))?;
    let object_path = dir.join("axiom_native.obj");
    let source_path = dir.join("main.rs");
    let result = (|| -> R<()> {
        std::fs::write(&object_path, &object)
            .map_err(|e| format!("cannot write generated object: {e}"))?;
        let kinds = meta
            .param_kinds
            .iter()
            .map(u8::to_string)
            .collect::<Vec<_>>()
            .join(", ");
        let bounds = meta
            .param_bounds
            .iter()
            .map(|(l, h)| format!("({l:?}, {h:?})"))
            .collect::<Vec<_>>()
            .join(", ");
        let source = format!(
            "const PARAM_KINDS: &[u8] = &[{kinds}];\nconst PARAM_BOUNDS: &[(&str, &str)] = &[{bounds}];\nconst RESULT_KIND: u8 = {};\n{}",
            meta.result_kind,
            include_str!("runtime_main.rs")
        );
        std::fs::write(&source_path, source)
            .map_err(|e| format!("cannot write runtime wrapper: {e}"))?;
        let rustc = std::env::var("RUSTC").unwrap_or_else(|_| "rustc".into());
        let output = Command::new(&rustc)
            .arg("--edition=2024")
            .arg("--crate-name")
            .arg("axiom_program")
            .arg("-C")
            .arg("opt-level=2")
            .arg("-C")
            .arg("debuginfo=0")
            .arg(&source_path)
            .arg("-o")
            .arg(out)
            .arg("-C")
            .arg(format!("link-arg={}", object_path.display()))
            .output()
            .map_err(|e| format!("cannot run rustc for native link: {e}"))?;
        if !output.status.success() {
            let stderr = String::from_utf8_lossy(&output.stderr);
            return Err(format!("native link failed:\n{stderr}").into());
        }
        Ok(())
    })();
    let _ = std::fs::remove_dir_all(&dir);
    result?;
    Ok(entry_name)
}
