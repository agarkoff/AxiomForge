//! Native code generation for verified pure modules.
//!
//! User functions become machine code emitted by Cranelift. A small Rust
//! runtime, embedded in the compiler as source, supplies exact integers,
//! command-line parsing and output, and is linked with the generated object.
use super::*;
use crate::proofs::{ElisionMode, ElisionStats, ProofKind, ProofSet};
use cranelift_codegen::Context;
use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::types::I64;
use cranelift_codegen::ir::{
    AbiParam, Block, Function, InstBuilder, MemFlagsData, TrapCode, UserFuncName, Value,
};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext, Variable};
use cranelift_module::{FuncId, Linkage, Module as _, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};
use std::cell::RefCell;
use std::collections::{BTreeMap as Map, BTreeSet};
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
    array_slice: FuncId,
    array_slice_unchecked: FuncId,
    fail: FuncId,
    alloc: FuncId,
    text_literal: FuncId,
    text_len: FuncId,
    text_eq: FuncId,
    text_ne: FuncId,
    bytes_eq: FuncId,
    bytes_ne: FuncId,
    text_lt: FuncId,
    text_le: FuncId,
    text_gt: FuncId,
    text_ge: FuncId,
    text_concat: FuncId,
    text_slice: FuncId,
    text_slice_unchecked: FuncId,
    starts_with: FuncId,
    trim: FuncId,
    parse_int: FuncId,
    parse_bool: FuncId,
    int_to_text: FuncId,
    read_line: FuncId,
    print_text: FuncId,
    println_text: FuncId,
    println_int: FuncId,
    println_bool: FuncId,
    read_file: FuncId,
    write_file: FuncId,
    now_ms: FuncId,
    sleep_ms: FuncId,
    random_bounded: FuncId,
    scheduler_new: FuncId,
    scheduler_schedule: FuncId,
    scheduler_cancel: FuncId,
    scheduler_next_due: FuncId,
    scheduler_take: FuncId,
    network_request: FuncId,
    network_retry: FuncId,
    make_some: FuncId,
    make_none: FuncId,
    make_ok: FuncId,
    make_err: FuncId,
    loop_enter: FuncId,
    loop_iter_begin: FuncId,
    loop_iter_commit: FuncId,
    loop_exit_begin: FuncId,
    loop_exit_commit: FuncId,
    deep_copy: FuncId,
    deep_eq: FuncId,
    deep_cmp: FuncId,
    array_relocate: FuncId,
    return_escape: FuncId,
    ext_call: FuncId,
    text_index_of: FuncId,
    text_split: FuncId,
    text_join: FuncId,
    ends_with: FuncId,
    list_empty: FuncId,
    list_singleton: FuncId,
    list_prepend: FuncId,
    list_append: FuncId,
    list_head: FuncId,
    list_tail: FuncId,
    list_reverse: FuncId,
    list_slice: FuncId,
    list_slice_unchecked: FuncId,
    list_contains: FuncId,
    list_index_of: FuncId,
    list_insert: FuncId,
    list_remove: FuncId,
    list_sort: FuncId,
    array_to_list: FuncId,
    list_to_array: FuncId,
    map_empty: FuncId,
    map_put: FuncId,
    map_get: FuncId,
    map_contains: FuncId,
    map_size: FuncId,
    map_remove: FuncId,
    map_keys: FuncId,
    map_values: FuncId,
    map_merge: FuncId,
    set_empty: FuncId,
    set_insert: FuncId,
    set_remove: FuncId,
    set_contains: FuncId,
    set_size: FuncId,
    json_parse: FuncId,
    json_encode: FuncId,
    json_decimal: FuncId,
    json_decimal_text: FuncId,
    text_to_bytes: FuncId,
    bytes_to_text: FuncId,
    bytes_len: FuncId,
    bytes_slice: FuncId,
    bytes_slice_unchecked: FuncId,
    bytes_concat: FuncId,
    bytes_to_hex: FuncId,
    bytes_from_hex: FuncId,
    bytes_to_base64: FuncId,
    bytes_from_base64: FuncId,
    percent_encode: FuncId,
    percent_decode: FuncId,
    url_parse: FuncId,
    url_format: FuncId,
    url_parse_query: FuncId,
    url_format_query: FuncId,
    http_parse_request: FuncId,
    http_format_request: FuncId,
    http_parse_response: FuncId,
    http_format_response: FuncId,
    http_header_get: FuncId,
    http_header_put: FuncId,
    http_header_remove: FuncId,
    channel_new: FuncId,
    channel_send: FuncId,
    channel_recv: FuncId,
    channel_try_recv: FuncId,
    channel_close: FuncId,
    channel_is_closed: FuncId,
    select_recv: FuncId,
    await_task: FuncId,
    await_timeout: FuncId,
    cancel_task: FuncId,
    task_cancelled: FuncId,
    task_scope_enter: FuncId,
    task_scope_exit: FuncId,
    spawn: FuncId,
}

fn declare_runtime(module: &mut ObjectModule) -> R<Runtime> {
    let unary = [
        "axiom_neg",
        "axiom_array_len",
        "axiom_alloc",
        "axiom_text_literal",
        "axiom_text_len",
        "axiom_text_trim",
        "axiom_parse_int",
        "axiom_parse_bool",
        "axiom_int_to_text",
        "axiom_read_line",
        "axiom_print_text",
        "axiom_println_text",
        "axiom_println_int",
        "axiom_println_bool",
        "axiom_read_file",
        "axiom_now_ms",
        "axiom_sleep_ms",
        "axiom_random_bounded",
        "axiom_scheduler_new",
        "axiom_network_request",
        "axiom_make_some",
        "axiom_make_none",
        "axiom_make_ok",
        "axiom_make_err",
        "axiom_list_singleton",
        "axiom_list_head",
        "axiom_list_tail",
        "axiom_list_reverse",
        "axiom_array_to_list",
        "axiom_list_to_array",
        "axiom_map_size",
        "axiom_map_keys",
        "axiom_map_values",
        "axiom_set_size",
        "axiom_json_parse",
        "axiom_json_encode",
        "axiom_json_decimal",
        "axiom_json_decimal_text",
        "axiom_text_to_bytes",
        "axiom_bytes_to_text",
        "axiom_bytes_len",
        "axiom_bytes_to_hex",
        "axiom_bytes_from_hex",
        "axiom_bytes_to_base64",
        "axiom_bytes_from_base64",
        "axiom_percent_encode",
        "axiom_percent_decode",
        "axiom_url_parse",
        "axiom_url_format",
        "axiom_url_parse_query",
        "axiom_url_format_query",
        "axiom_http_parse_request",
        "axiom_http_format_request",
        "axiom_http_parse_response",
        "axiom_http_format_response",
        "axiom_channel_new",
        "axiom_channel_recv",
        "axiom_channel_try_recv",
        "axiom_channel_close",
        "axiom_channel_is_closed",
        "axiom_await",
        "axiom_cancel",
    ];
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
        "axiom_text_eq",
        "axiom_text_ne",
        "axiom_bytes_eq",
        "axiom_bytes_ne",
        "axiom_text_lt",
        "axiom_text_le",
        "axiom_text_gt",
        "axiom_text_ge",
        "axiom_text_concat",
        "axiom_text_starts_with",
        "axiom_write_file",
        "axiom_deep_copy",
        "axiom_array_relocate",
        "axiom_scheduler_cancel",
        "axiom_network_retry",
        "axiom_scheduler_next_due",
        "axiom_scheduler_take",
        "axiom_text_index_of",
        "axiom_text_split",
        "axiom_text_join",
        "axiom_text_ends_with",
        "axiom_list_prepend",
        "axiom_list_append",
        "axiom_bytes_concat",
        "axiom_http_header_get",
        "axiom_http_header_remove",
        "axiom_list_remove",
        "axiom_list_sort",
        "axiom_channel_send",
        "axiom_select_recv",
        "axiom_await_timeout",
    ];
    let ternary = [
        "axiom_array_set",
        "axiom_array_slice",
        "axiom_array_slice_unchecked",
        "axiom_text_slice",
        "axiom_text_slice_unchecked",
        "axiom_list_slice",
        "axiom_list_slice_unchecked",
        "axiom_list_contains",
        "axiom_list_index_of",
        "axiom_list_insert",
        "axiom_return_escape",
        "axiom_map_get",
        "axiom_map_contains",
        "axiom_deep_eq",
        "axiom_bytes_slice",
        "axiom_bytes_slice_unchecked",
        "axiom_http_header_put",
        "axiom_deep_cmp",
        "axiom_map_remove",
        "axiom_map_merge",
        "axiom_set_insert",
        "axiom_set_remove",
        "axiom_set_contains",
    ];
    let quad = ["axiom_map_put", "axiom_scheduler_schedule"];
    let zeroarg = [
        "axiom_loop_enter",
        "axiom_loop_iter_begin",
        "axiom_loop_iter_commit",
        "axiom_loop_exit_begin",
        "axiom_loop_exit_commit",
        "axiom_list_empty",
        "axiom_map_empty",
        "axiom_set_empty",
        "axiom_task_cancelled",
        "axiom_task_scope_enter",
        "axiom_task_scope_exit",
    ];
    let mut ids: Map<String, FuncId> = Map::new();
    for name in zeroarg {
        let mut sig = module.make_signature();
        sig.returns.push(AbiParam::new(I64));
        ids.insert(
            name.into(),
            module
                .declare_function(name, Linkage::Import, &sig)
                .map_err(|e| format!("codegen: {e}"))?,
        );
    }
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
    for name in ternary {
        let mut sig = module.make_signature();
        sig.params.push(AbiParam::new(I64));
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
    for name in quad {
        let mut sig = module.make_signature();
        for _ in 0..4 {
            sig.params.push(AbiParam::new(I64));
        }
        sig.returns.push(AbiParam::new(I64));
        ids.insert(
            name.into(),
            module
                .declare_function(name, Linkage::Import, &sig)
                .map_err(|e| format!("codegen: {e}"))?,
        );
    }
    let mut fail_sig = module.make_signature();
    fail_sig.returns.push(AbiParam::new(I64));
    let fail = module
        .declare_function("axiom_fail", Linkage::Import, &fail_sig)
        .map_err(|e| format!("codegen: {e}"))?;
    let mut ext_sig = module.make_signature();
    for _ in 0..19 {
        ext_sig.params.push(AbiParam::new(I64));
    }
    ext_sig.returns.push(AbiParam::new(I64));
    let ext_call = module
        .declare_function("axiom_ext_call", Linkage::Import, &ext_sig)
        .map_err(|e| format!("codegen: {e}"))?;
    let mut spawn_sig = module.make_signature();
    for _ in 0..19 {
        spawn_sig.params.push(AbiParam::new(I64));
    }
    spawn_sig.returns.push(AbiParam::new(I64));
    let spawn = module
        .declare_function("axiom_spawn", Linkage::Import, &spawn_sig)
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
        array_set: ids["axiom_array_set"],
        array_slice: ids["axiom_array_slice"],
        array_slice_unchecked: ids["axiom_array_slice_unchecked"],
        fail,
        alloc: ids["axiom_alloc"],
        text_literal: ids["axiom_text_literal"],
        text_len: ids["axiom_text_len"],
        text_eq: ids["axiom_text_eq"],
        text_ne: ids["axiom_text_ne"],
        bytes_eq: ids["axiom_bytes_eq"],
        bytes_ne: ids["axiom_bytes_ne"],
        text_lt: ids["axiom_text_lt"],
        text_le: ids["axiom_text_le"],
        text_gt: ids["axiom_text_gt"],
        text_ge: ids["axiom_text_ge"],
        text_concat: ids["axiom_text_concat"],
        text_slice: ids["axiom_text_slice"],
        text_slice_unchecked: ids["axiom_text_slice_unchecked"],
        starts_with: ids["axiom_text_starts_with"],
        trim: ids["axiom_text_trim"],
        parse_int: ids["axiom_parse_int"],
        parse_bool: ids["axiom_parse_bool"],
        int_to_text: ids["axiom_int_to_text"],
        read_line: ids["axiom_read_line"],
        print_text: ids["axiom_print_text"],
        println_text: ids["axiom_println_text"],
        println_int: ids["axiom_println_int"],
        println_bool: ids["axiom_println_bool"],
        read_file: ids["axiom_read_file"],
        write_file: ids["axiom_write_file"],
        now_ms: ids["axiom_now_ms"],
        sleep_ms: ids["axiom_sleep_ms"],
        random_bounded: ids["axiom_random_bounded"],
        scheduler_new: ids["axiom_scheduler_new"],
        scheduler_schedule: ids["axiom_scheduler_schedule"],
        scheduler_cancel: ids["axiom_scheduler_cancel"],
        scheduler_next_due: ids["axiom_scheduler_next_due"],
        scheduler_take: ids["axiom_scheduler_take"],
        network_request: ids["axiom_network_request"],
        network_retry: ids["axiom_network_retry"],
        make_some: ids["axiom_make_some"],
        make_none: ids["axiom_make_none"],
        make_ok: ids["axiom_make_ok"],
        make_err: ids["axiom_make_err"],
        loop_enter: ids["axiom_loop_enter"],
        loop_iter_begin: ids["axiom_loop_iter_begin"],
        loop_iter_commit: ids["axiom_loop_iter_commit"],
        loop_exit_begin: ids["axiom_loop_exit_begin"],
        loop_exit_commit: ids["axiom_loop_exit_commit"],
        deep_copy: ids["axiom_deep_copy"],
        deep_eq: ids["axiom_deep_eq"],
        deep_cmp: ids["axiom_deep_cmp"],
        array_relocate: ids["axiom_array_relocate"],
        return_escape: ids["axiom_return_escape"],
        ext_call,
        text_index_of: ids["axiom_text_index_of"],
        text_split: ids["axiom_text_split"],
        text_join: ids["axiom_text_join"],
        ends_with: ids["axiom_text_ends_with"],
        list_empty: ids["axiom_list_empty"],
        list_singleton: ids["axiom_list_singleton"],
        list_prepend: ids["axiom_list_prepend"],
        list_append: ids["axiom_list_append"],
        list_head: ids["axiom_list_head"],
        list_tail: ids["axiom_list_tail"],
        list_reverse: ids["axiom_list_reverse"],
        list_slice: ids["axiom_list_slice"],
        list_slice_unchecked: ids["axiom_list_slice_unchecked"],
        list_contains: ids["axiom_list_contains"],
        list_index_of: ids["axiom_list_index_of"],
        list_insert: ids["axiom_list_insert"],
        list_remove: ids["axiom_list_remove"],
        list_sort: ids["axiom_list_sort"],
        array_to_list: ids["axiom_array_to_list"],
        list_to_array: ids["axiom_list_to_array"],
        map_empty: ids["axiom_map_empty"],
        map_put: ids["axiom_map_put"],
        map_get: ids["axiom_map_get"],
        map_contains: ids["axiom_map_contains"],
        map_size: ids["axiom_map_size"],
        map_remove: ids["axiom_map_remove"],
        map_keys: ids["axiom_map_keys"],
        map_values: ids["axiom_map_values"],
        map_merge: ids["axiom_map_merge"],
        set_empty: ids["axiom_set_empty"],
        set_insert: ids["axiom_set_insert"],
        set_remove: ids["axiom_set_remove"],
        set_contains: ids["axiom_set_contains"],
        set_size: ids["axiom_set_size"],
        json_parse: ids["axiom_json_parse"],
        json_encode: ids["axiom_json_encode"],
        json_decimal: ids["axiom_json_decimal"],
        json_decimal_text: ids["axiom_json_decimal_text"],
        text_to_bytes: ids["axiom_text_to_bytes"],
        bytes_to_text: ids["axiom_bytes_to_text"],
        bytes_len: ids["axiom_bytes_len"],
        bytes_slice: ids["axiom_bytes_slice"],
        bytes_slice_unchecked: ids["axiom_bytes_slice_unchecked"],
        bytes_concat: ids["axiom_bytes_concat"],
        bytes_to_hex: ids["axiom_bytes_to_hex"],
        bytes_from_hex: ids["axiom_bytes_from_hex"],
        bytes_to_base64: ids["axiom_bytes_to_base64"],
        bytes_from_base64: ids["axiom_bytes_from_base64"],
        percent_encode: ids["axiom_percent_encode"],
        percent_decode: ids["axiom_percent_decode"],
        url_parse: ids["axiom_url_parse"],
        url_format: ids["axiom_url_format"],
        url_parse_query: ids["axiom_url_parse_query"],
        url_format_query: ids["axiom_url_format_query"],
        http_parse_request: ids["axiom_http_parse_request"],
        http_format_request: ids["axiom_http_format_request"],
        http_parse_response: ids["axiom_http_parse_response"],
        http_format_response: ids["axiom_http_format_response"],
        http_header_get: ids["axiom_http_header_get"],
        http_header_put: ids["axiom_http_header_put"],
        http_header_remove: ids["axiom_http_header_remove"],
        channel_new: ids["axiom_channel_new"],
        channel_send: ids["axiom_channel_send"],
        channel_recv: ids["axiom_channel_recv"],
        channel_try_recv: ids["axiom_channel_try_recv"],
        channel_close: ids["axiom_channel_close"],
        channel_is_closed: ids["axiom_channel_is_closed"],
        select_recv: ids["axiom_select_recv"],
        await_task: ids["axiom_await"],
        await_timeout: ids["axiom_await_timeout"],
        cancel_task: ids["axiom_cancel"],
        task_cancelled: ids["axiom_task_cancelled"],
        task_scope_enter: ids["axiom_task_scope_enter"],
        task_scope_exit: ids["axiom_task_scope_exit"],
        spawn,
    })
}

fn truthy(b: &mut FunctionBuilder, value: Value) -> Value {
    let zero = b.ins().iconst(I64, 0);
    b.ins().icmp(IntCC::NotEqual, value, zero)
}

fn async_builtin_kind(name: &str) -> Option<&'static str> {
    match name {
        "channel_new"
        | "channel_send"
        | "channel_recv"
        | "channel_try_recv"
        | "channel_close"
        | "channel_is_closed"
        | "select_recv"
        | "await"
        | "await_timeout"
        | "cancel"
        | "task_cancelled" => Some(match name {
            "channel_new" => "channel_new",
            "channel_send" => "channel_send",
            "channel_recv" => "channel_recv",
            "channel_try_recv" => "channel_try_recv",
            "channel_close" => "channel_close",
            "channel_is_closed" => "channel_is_closed",
            "select_recv" => "select_recv",
            "await" => "await",
            "await_timeout" => "await_timeout",
            "cancel" => "cancel",
            _ => "task_cancelled",
        }),
        _ => None,
    }
}

#[derive(Clone)]
struct DescDef {
    kind: u8,
    a: u32,
    b: u32,
    lo: String,
    hi: String,
    fields: Vec<u32>,
    field_names: Vec<String>,
    variants: Vec<Vec<u32>>,
    variant_names: Vec<String>,
}
struct DescTable {
    by_key: Map<String, u32>,
    defs: Vec<DescDef>,
}
impl DescTable {
    fn build(module: &Module) -> R<Self> {
        let mut table = Self {
            by_key: Map::new(),
            defs: vec![],
        };
        for rec in &module.records {
            for (_, ty) in &rec.fields {
                table.intern(ty, module)?;
            }
        }
        for decl in &module.enums {
            for (_, payload) in &decl.variants {
                for ty in payload {
                    table.intern(ty, module)?;
                }
            }
        }
        for f in &module.funs {
            for (_, ty) in &f.args {
                table.intern(ty, module)?;
            }
            table.intern(&f.out, module)?;
        }
        for p in &module.procs {
            for (_, ty) in &p.args {
                table.intern(ty, module)?;
            }
            if let Some(ty) = &p.out {
                table.intern(ty, module)?;
            }
            table.intern_stmts(&p.body, module)?;
        }
        for service in &module.services {
            table.intern(&service.key, module)?;
            if let Some(f) = module.funs.iter().find(|f| f.name == service.handler) {
                for (_, ty) in &f.args {
                    table.intern(ty, module)?;
                }
                table.intern(&f.out, module)?;
            } else if let Some(p) = module.procs.iter().find(|p| p.name == service.handler) {
                for (_, ty) in &p.args {
                    table.intern(ty, module)?;
                }
                if let Some(ty) = &p.out {
                    table.intern(ty, module)?;
                }
            }
        }
        Ok(table)
    }
    fn intern_stmts(&mut self, stmts: &[Stmt], module: &Module) -> R<()> {
        for stmt in stmts {
            match stmt {
                Stmt::Let { ty, .. } => {
                    self.intern(ty, module)?;
                }
                Stmt::Call {
                    proc,
                    mode: CallMode::Bind { ty, .. },
                    ..
                } => {
                    let _ = proc;
                    self.intern(ty, module)?;
                }
                Stmt::Spawn { ty: Some(ty), .. } => {
                    self.intern(ty, module)?;
                }
                Stmt::If {
                    then_body,
                    else_body,
                    ..
                } => {
                    self.intern_stmts(then_body, module)?;
                    self.intern_stmts(else_body, module)?;
                }
                Stmt::While { body, .. } | Stmt::Block(body) => {
                    self.intern_stmts(body, module)?;
                }
                _ => {}
            }
        }
        Ok(())
    }
    fn intern(&mut self, ty: &Ty, module: &Module) -> R<u32> {
        let owned_ty = crate::imp::erase_view(ty);
        let ty = &owned_ty;
        let key = format!("{ty:?}");
        if let Some(id) = self.by_key.get(&key) {
            return Ok(*id);
        }
        let id = self.defs.len() as u32;
        self.by_key.insert(key, id);
        self.defs.push(DescDef {
            kind: 0,
            a: 0,
            b: 0,
            lo: String::new(),
            hi: String::new(),
            fields: vec![],
            field_names: vec![],
            variants: vec![],
            variant_names: vec![],
        });
        let def = match ty {
            Ty::Bool => DescDef {
                lo: String::new(),
                hi: String::new(),
                kind: 0,
                a: 0,
                b: 0,
                fields: vec![],
                field_names: vec![],
                variants: vec![],
                variant_names: vec![],
            },
            Ty::Int(lo, hi) => DescDef {
                lo: lo.as_ref().map(ToString::to_string).unwrap_or_default(),
                hi: hi.as_ref().map(ToString::to_string).unwrap_or_default(),
                kind: 1,
                a: 0,
                b: 0,
                fields: vec![],
                field_names: vec![],
                variants: vec![],
                variant_names: vec![],
            },
            Ty::Text => DescDef {
                lo: String::new(),
                hi: String::new(),
                kind: 2,
                a: 0,
                b: 0,
                fields: vec![],
                field_names: vec![],
                variants: vec![],
                variant_names: vec![],
            },
            Ty::Bytes => DescDef {
                lo: String::new(),
                hi: String::new(),
                kind: 10,
                a: 0,
                b: 0,
                fields: vec![],
                field_names: vec![],
                variants: vec![],
                variant_names: vec![],
            },
            Ty::Array(elem) | Ty::Slice(elem) => DescDef {
                lo: String::new(),
                hi: String::new(),
                kind: 3,
                a: self.intern(elem.as_ref(), module)?,
                b: 0,
                fields: vec![],
                field_names: vec![],
                variants: vec![],
                variant_names: vec![],
            },
            Ty::Record(name) => {
                let rec = find_record_decl(module, name.as_str())
                    .ok_or_else(|| format!("codegen: unknown record {name}"))?;
                let mut fields = vec![];
                let mut field_names = vec![];
                for (fname, fty) in &rec.fields {
                    fields.push(self.intern(fty, module)?);
                    field_names.push(fname.clone());
                }
                DescDef {
                    lo: String::new(),
                    hi: String::new(),
                    kind: 4,
                    a: 0,
                    b: 0,
                    fields,
                    field_names,
                    variants: vec![],
                    variant_names: vec![],
                }
            }
            Ty::Enum(name) => {
                let decl = find_enum_decl(module, name)
                    .ok_or_else(|| format!("codegen: unknown enum {name}"))?;
                let mut variants: Vec<Vec<u32>> = vec![];
                let mut variant_names = vec![];
                for (vname, payload) in &decl.variants {
                    let mut ids = vec![];
                    for pty in payload {
                        ids.push(self.intern(pty, module)?);
                    }
                    variants.push(ids);
                    variant_names.push(vname.clone());
                }
                DescDef {
                    lo: String::new(),
                    hi: String::new(),
                    kind: 5,
                    a: 0,
                    b: 0,
                    fields: vec![],
                    field_names: vec![],
                    variants,
                    variant_names,
                }
            }
            Ty::Option(inner) => DescDef {
                lo: String::new(),
                hi: String::new(),
                kind: 6,
                a: self.intern(inner.as_ref(), module)?,
                b: 0,
                fields: vec![],
                field_names: vec![],
                variants: vec![],
                variant_names: vec![],
            },
            Ty::Result(ok, err) => DescDef {
                lo: String::new(),
                hi: String::new(),
                kind: 7,
                a: self.intern(ok, module)?,
                b: self.intern(err, module)?,
                fields: vec![],
                field_names: vec![],
                variants: vec![],
                variant_names: vec![],
            },
            Ty::List(elem) => DescDef {
                lo: String::new(),
                hi: String::new(),
                kind: 8,
                a: self.intern(elem.as_ref(), module)?,
                b: 0,
                fields: vec![],
                field_names: vec![],
                variants: vec![],
                variant_names: vec![],
            },
            Ty::Map(key, value) => DescDef {
                lo: String::new(),
                hi: String::new(),
                kind: 9,
                a: self.intern(key.as_ref(), module)?,
                b: self.intern(value.as_ref(), module)?,
                fields: vec![],
                field_names: vec![],
                variants: vec![],
                variant_names: vec![],
            },
            Ty::Set(elem) => DescDef {
                lo: String::new(),
                hi: String::new(),
                kind: 11,
                a: self.intern(elem.as_ref(), module)?,
                b: 0,
                fields: vec![],
                field_names: vec![],
                variants: vec![],
                variant_names: vec![],
            },
            Ty::View(_) => unreachable!(),
            Ty::Task(inner) | Ty::Channel(inner) => DescDef {
                lo: String::new(),
                hi: String::new(),
                kind: 12,
                a: self.intern(inner.as_ref(), module)?,
                b: 0,
                fields: vec![],
                field_names: vec![],
                variants: vec![],
                variant_names: vec![],
            },
        };
        self.defs[id as usize] = def;
        Ok(id)
    }
    fn source(&self) -> String {
        let mut out = String::from("const AXIOM_DESCS: &[AxiomDesc] = &[\n");
        for def in &self.defs {
            let fields = def
                .fields
                .iter()
                .map(u32::to_string)
                .collect::<Vec<_>>()
                .join(", ");
            let field_names = def
                .field_names
                .iter()
                .map(|name| format!("{name:?}"))
                .collect::<Vec<_>>()
                .join(", ");
            let variants = def
                .variants
                .iter()
                .map(|v| {
                    format!(
                        "&[{}]",
                        v.iter().map(u32::to_string).collect::<Vec<_>>().join(", ")
                    )
                })
                .collect::<Vec<_>>()
                .join(", ");
            let variant_names = def
                .variant_names
                .iter()
                .map(|name| format!("{name:?}"))
                .collect::<Vec<_>>()
                .join(", ");
            out.push_str(&format!(
                "    AxiomDesc {{ kind: {}, a: {}, b: {}, lo: {:?}, hi: {:?}, fields: &[{fields}], field_names: &[{field_names}], variants: &[{variants}], variant_names: &[{variant_names}] }},\n",
                def.kind, def.a, def.b, def.lo, def.hi
            ));
        }
        out.push_str("];\n");
        out
    }
}

struct Layout {
    record_fields: Map<String, Vec<(String, Ty)>>,
    enum_variants: Map<String, Vec<(String, Vec<Ty>)>>,
    proc_modifies: Map<String, Vec<usize>>,
    extern_procs: Map<String, (Vec<Ty>, Option<Ty>)>,
    proc_signatures: Map<String, (Vec<Ty>, Option<Ty>)>,
    has_concurrency: bool,
    module: Module,
    descs: RefCell<DescTable>,
}

impl Layout {
    fn desc_id(&self, ty: &Ty) -> R<u32> {
        let mut descs = self.descs.borrow_mut();
        descs.intern(ty, &self.module)
    }

    fn desc_source(&self) -> String {
        self.descs.borrow().source()
    }
}

fn stmts_have_spawn(stmts: &[Stmt]) -> bool {
    stmts.iter().any(|stmt| match stmt {
        Stmt::Spawn { .. } => true,
        Stmt::If {
            then_body,
            else_body,
            ..
        } => stmts_have_spawn(then_body) || stmts_have_spawn(else_body),
        Stmt::While { body, .. } | Stmt::Block(body) | Stmt::Provide { body, .. } => {
            stmts_have_spawn(body)
        }
        _ => false,
    })
}

fn build_layout(module: &Module) -> R<Layout> {
    let mut record_fields = Map::new();
    for rec in builtin_records() {
        record_fields.insert(rec.name.clone(), rec.fields);
    }
    for rec in &module.records {
        record_fields.insert(rec.name.clone(), rec.fields.clone());
    }
    let mut enum_variants = Map::new();
    for decl in crate::registry::builtin_enums() {
        enum_variants.insert(decl.name.clone(), decl.variants);
    }
    for decl in &module.enums {
        enum_variants.insert(decl.name.clone(), decl.variants.clone());
    }
    let mut proc_modifies = Map::new();
    let mut extern_procs = Map::new();
    for p in &module.procs {
        if p.external {
            extern_procs.insert(
                p.name.clone(),
                (
                    p.args.iter().map(|(_, ty)| ty.clone()).collect(),
                    p.out.clone(),
                ),
            );
        }
        let indices = p
            .modifies
            .iter()
            .filter_map(|name| p.args.iter().position(|(n, _)| n == name))
            .collect::<Vec<_>>();
        proc_modifies.insert(p.name.clone(), indices);
    }
    let mut proc_signatures: Map<String, (Vec<Ty>, Option<Ty>)> = Map::new();
    let mut has_concurrency = false;
    for p in &module.procs {
        if !p.external {
            proc_signatures.insert(
                p.name.clone(),
                (
                    p.args.iter().map(|(_, ty)| ty.clone()).collect(),
                    p.out.clone(),
                ),
            );
        }
        if p.effects.iter().any(|e| e == "async") || stmts_have_spawn(&p.body) {
            has_concurrency = true;
        }
    }
    let descs = RefCell::new(DescTable::build(module)?);
    Ok(Layout {
        record_fields,
        enum_variants,
        proc_modifies,
        extern_procs,
        proc_signatures,
        has_concurrency,
        module: module.clone(),
        descs,
    })
}

struct Cg<'a> {
    module: &'a mut ObjectModule,
    rt: &'a Runtime,
    func_ids: &'a Map<String, FuncId>,
    func_types: &'a Map<String, Ty>,
    literals: &'a Map<String, usize>,
    layout: &'a Layout,
    proofs: &'a ProofSet,
    mode: ElisionMode,
    stats: &'a RefCell<ElisionStats>,
    symbol: &'a str,
    task_thunks: Option<&'a Map<String, FuncId>>,
}

impl Cg<'_> {
    fn call_rt(&mut self, b: &mut FunctionBuilder, id: FuncId, args: &[Value]) -> Value {
        let fref = self.module.declare_func_in_func(id, b.func);
        let call = b.ins().call(fref, args);
        b.inst_results(call)[0]
    }

    fn type_desc(&self, ty: &Ty) -> R<u32> {
        self.layout.desc_id(ty)
    }

    fn key_desc(&self, ty: &Ty) -> R<u64> {
        Ok(self.type_desc(ty)? as u64)
    }

    fn take_guard(&mut self, node: Option<u64>, kind: ProofKind) -> bool {
        let elided = self.mode == ElisionMode::Release
            && node.is_some_and(|node_id| self.proofs.is_proven(self.symbol, node_id, kind));
        self.stats.borrow_mut().record_guard(kind, elided);
        elided
    }

    fn take_short_div_guard(&mut self, node: Option<u64>, kind: ProofKind) -> bool {
        let elided = self.mode == ElisionMode::Release
            && node.is_some_and(|node_id| {
                self.proofs
                    .is_proven(self.symbol, node_id, ProofKind::NonZeroDivisor)
                    && self.proofs.is_proven(self.symbol, node_id, kind)
            });
        self.stats.borrow_mut().record_guard(kind, elided);
        elided
    }

    fn decode_small(&mut self, b: &mut FunctionBuilder, value: Value) -> Value {
        let one = b.ins().iconst(I64, 1);
        b.ins().sshr(value, one)
    }

    fn encode_small_value(&mut self, b: &mut FunctionBuilder, value: Value) -> Value {
        let one = b.ins().iconst(I64, 1);
        let shifted = b.ins().ishl(value, one);
        b.ins().bor(shifted, one)
    }

    fn emit_short_arith(
        &mut self,
        b: &mut FunctionBuilder,
        op: &str,
        lhs: Value,
        rhs: Value,
        node: Option<u64>,
    ) -> Value {
        let (kind, allow_div) = match op {
            "+" => (ProofKind::ShortAdd, false),
            "-" => (ProofKind::ShortSub, false),
            "*" => (ProofKind::ShortMul, false),
            "/" => (ProofKind::ShortDiv, true),
            "%" => (ProofKind::ShortRem, true),
            _ => unreachable!(),
        };
        let elided = if allow_div {
            self.take_short_div_guard(node, kind)
        } else {
            self.take_guard(node, kind)
        };
        if elided {
            let a = self.decode_small(b, lhs);
            let c = self.decode_small(b, rhs);
            let value = match op {
                "+" => b.ins().iadd(a, c),
                "-" => b.ins().isub(a, c),
                "*" => b.ins().imul(a, c),
                "/" => b.ins().sdiv(a, c),
                "%" => b.ins().srem(a, c),
                _ => unreachable!(),
            };
            return self.encode_small_value(b, value);
        }
        let id = match op {
            "+" => self.rt.add,
            "-" => self.rt.sub,
            "*" => self.rt.mul,
            "/" => self.rt.div,
            "%" => self.rt.rem,
            _ => unreachable!(),
        };
        self.call_rt(b, id, &[lhs, rhs])
    }

    fn emit_short_cmp(
        &mut self,
        b: &mut FunctionBuilder,
        op: &str,
        lhs: Value,
        rhs: Value,
        node: Option<u64>,
    ) -> Value {
        if self.take_guard(node, ProofKind::ShortCmp) {
            let a = self.decode_small(b, lhs);
            let c = self.decode_small(b, rhs);
            let cc = match op {
                "==" => IntCC::Equal,
                "!=" => IntCC::NotEqual,
                "<" => IntCC::SignedLessThan,
                "<=" => IntCC::SignedLessThanOrEqual,
                ">" => IntCC::SignedGreaterThan,
                ">=" => IntCC::SignedGreaterThanOrEqual,
                _ => unreachable!(),
            };
            let flag = b.ins().icmp(cc, a, c);
            return b.ins().uextend(I64, flag);
        }
        let id = match op {
            "==" => self.rt.eq,
            "!=" => self.rt.ne,
            "<" => self.rt.lt,
            "<=" => self.rt.le,
            ">" => self.rt.gt,
            ">=" => self.rt.ge,
            _ => unreachable!(),
        };
        self.call_rt(b, id, &[lhs, rhs])
    }

    fn emit_proven_index_load(
        &mut self,
        b: &mut FunctionBuilder,
        array: Value,
        index: Value,
    ) -> Value {
        let mem = MemFlagsData::trusted();
        let one = b.ins().iconst(I64, 1);
        let tagged_index = b.ins().isub(index, one);
        let shift = b.ins().iconst(I64, 2);
        let offset = b.ins().ishl(tagged_index, shift);
        let data = b.ins().load(I64, mem, array, 8);
        let address = b.ins().iadd(data, offset);
        b.ins().load(I64, mem, address, 0)
    }

    fn emit_proven_index_store(
        &mut self,
        b: &mut FunctionBuilder,
        array: Value,
        index: Value,
        value: Value,
    ) {
        let mem = MemFlagsData::trusted();
        let one = b.ins().iconst(I64, 1);
        let tagged_index = b.ins().isub(index, one);
        let shift = b.ins().iconst(I64, 2);
        let offset = b.ins().ishl(tagged_index, shift);
        let data = b.ins().load(I64, mem, array, 8);
        let address = b.ins().iadd(data, offset);
        b.ins().store(mem, value, address, 0);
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

    fn variants_of(&self, ty: &Ty) -> R<Vec<(String, Vec<Ty>)>> {
        match ty {
            Ty::Enum(name) => self
                .layout
                .enum_variants
                .get(name)
                .cloned()
                .ok_or_else(|| format!("codegen: unknown enum {name}").into()),
            Ty::Option(inner) => Ok(vec![
                ("Some".into(), vec![(**inner).clone()]),
                ("None".into(), vec![]),
            ]),
            Ty::Result(ok, err) => Ok(vec![
                ("Ok".into(), vec![(**ok).clone()]),
                ("Err".into(), vec![(**err).clone()]),
            ]),
            _ => Err("codegen: match expects an enum, Option or Result".into()),
        }
    }

    fn expr_type(&self, x: &E, types: &Map<String, Ty>) -> R<Ty> {
        let (op, _) = split_node_id(x.0.as_str());
        if op == "text_lit" {
            return Ok(Ty::Text);
        }
        if let Some(encoded) = op.strip_prefix("@typed:") {
            return decode_ty(encoded);
        }
        if x.1.is_empty()
            && !op.starts_with("record_new:")
            && !op.starts_with("enum_new:")
            && !op.starts_with('@')
        {
            if matches!(op, "true" | "false") {
                return Ok(Ty::Bool);
            }
            if op.parse::<N>().is_ok() {
                return Ok(Ty::Int(None, None));
            }
            if let Some(ty) = types.get(op) {
                return Ok(ty.clone());
            }
            return Err(format!("codegen: unknown type for variable {op}").into());
        }
        if op == "move" {
            if x.1.len() != 1 {
                return Err("codegen: move expects one argument".into());
            }
            return self.expr_type(&x.1[0], types);
        }
        if let Some(bfn) = op
            .strip_prefix('@')
            .and_then(crate::registry::builtin_fn_id)
        {
            use crate::registry::BuiltinFn as B;
            return match bfn {
                B::Old => Err("codegen: old is not executable".into()),
                B::ToOwned => self.expr_type(&x.1[0], types),
                B::Length | B::TextIndexOf | B::MapSize | B::SetSize => Ok(Ty::Int(None, None)),
                B::StartsWith | B::EndsWith | B::MapContains | B::SetContains => Ok(Ty::Bool),
                B::Trim | B::IntToText | B::Join | B::JsonEncode => Ok(Ty::Text),
                B::Concat => match x.1.first().map(|a| self.expr_type(a, types)) {
                    Some(Ok(Ty::Bytes)) => Ok(Ty::Bytes),
                    _ => Ok(Ty::Text),
                },
                B::TextToBytes => Ok(Ty::Bytes),
                B::BytesToText | B::PercentDecode | B::UrlFormatQuery => {
                    Ok(Ty::Result(Box::new(Ty::Text), Box::new(Ty::Text)))
                }
                B::BytesToHex | B::BytesToBase64 | B::PercentEncode | B::UrlFormat => Ok(Ty::Text),
                B::BytesFromHex | B::BytesFromBase64 => {
                    Ok(Ty::Result(Box::new(Ty::Bytes), Box::new(Ty::Text)))
                }
                B::UrlParse => Ok(Ty::Result(
                    Box::new(Ty::Record("Url".into())),
                    Box::new(Ty::Text),
                )),
                B::UrlParseQuery => Ok(Ty::Result(
                    Box::new(Ty::Map(Box::new(Ty::Text), Box::new(Ty::Text))),
                    Box::new(Ty::Text),
                )),
                B::HttpParseRequest => Ok(Ty::Result(
                    Box::new(Ty::Record("HttpRequest".into())),
                    Box::new(Ty::Text),
                )),
                B::HttpParseResponse => Ok(Ty::Result(
                    Box::new(Ty::Record("HttpResponse".into())),
                    Box::new(Ty::Text),
                )),
                B::HttpFormatRequest | B::HttpFormatResponse => {
                    Ok(Ty::Result(Box::new(Ty::Bytes), Box::new(Ty::Text)))
                }
                B::HttpHeaderGet => Ok(Ty::Option(Box::new(Ty::Text))),
                B::HttpHeaderPut | B::HttpHeaderRemove => {
                    Ok(Ty::Map(Box::new(Ty::Text), Box::new(Ty::Text)))
                }
                B::Split => Ok(Ty::List(Box::new(Ty::Text))),
                B::JsonParse => Ok(Ty::Result(
                    Box::new(Ty::Enum("Json".into())),
                    Box::new(Ty::Text),
                )),
                B::JsonDecimal => Ok(Ty::Result(
                    Box::new(Ty::Enum("Json".into())),
                    Box::new(Ty::Text),
                )),
                B::JsonDecimalText => Ok(Ty::Result(
                    Box::new(Ty::Text),
                    Box::new(Ty::Text),
                )),
                B::ListSingleton => Ok(Ty::List(Box::new(self.expr_type(&x.1[0], types)?))),
                B::ListPrepend => self.expr_type(&x.1[1], types),
                B::ListAppend | B::MapPut | B::MapMerge | B::MapRemove | B::SetInsert
                | B::SetRemove => self.expr_type(&x.1[0], types),
                B::ListHead => match self.expr_type(&x.1[0], types)? {
                    Ty::List(inner) => Ok(Ty::Option(inner)),
                    _ => Err("codegen: list_head expects a List".into()),
                },
                B::ListTail | B::ListReverse | B::ListSlice | B::ListSort => {
                    let list_ty = self.expr_type(&x.1[0], types)?;
                    match list_ty {
                        Ty::List(_) => Ok(list_ty),
                        _ => Err(format!("codegen: {op} expects a List").into()),
                    }
                }
                B::ListContains => Ok(Ty::Bool),
                B::ListIndexOf => Ok(Ty::Int(None, None)),
                B::ListInsert | B::ListRemove => match self.expr_type(&x.1[0], types)? {
                    Ty::List(elem) => Ok(Ty::Option(Box::new(Ty::List(elem)))),
                    _ => Err(format!("codegen: {op} expects a List").into()),
                },
                B::ArrayToList => match self.expr_type(&x.1[0], types)? {
                    Ty::Array(elem) | Ty::Slice(elem) => Ok(Ty::List(elem)),
                    _ => Err("codegen: array_to_list expects an Array or Slice".into()),
                },
                B::ListToArray => match self.expr_type(&x.1[0], types)? {
                    Ty::List(elem) => Ok(Ty::Array(elem)),
                    _ => Err("codegen: list_to_array expects a List".into()),
                },
                B::MapGet => match self.expr_type(&x.1[0], types)? {
                    Ty::Map(_, value) => Ok(Ty::Option(value)),
                    _ => Err("codegen: map_get expects a Map".into()),
                },
                B::MapKeys => match self.expr_type(&x.1[0], types)? {
                    Ty::Map(key, _) => Ok(Ty::List(key)),
                    _ => Err("codegen: map_keys expects a Map".into()),
                },
                B::MapValues => match self.expr_type(&x.1[0], types)? {
                    Ty::Map(_, value) => Ok(Ty::List(value)),
                    _ => Err("codegen: map_values expects a Map".into()),
                },
                B::ListEmpty | B::MapEmpty | B::SetEmpty => {
                    Err("codegen: list_empty/map_empty/set_empty requires type context".into())
                }
                B::ParseInt => Ok(Ty::Result(
                    Box::new(Ty::Int(None, None)),
                    Box::new(Ty::Text),
                )),
                B::ParseBool => Ok(Ty::Result(Box::new(Ty::Bool), Box::new(Ty::Text))),
                B::Slice => match self.expr_type(&x.1[0], types)? {
                    Ty::Text => Ok(Ty::Text),
                    Ty::Bytes => Ok(Ty::Bytes),
                    Ty::Array(elem) | Ty::Slice(elem) => Ok(Ty::Slice(elem)),
                    _ => Err("codegen: slice expects Text, Bytes or an array".into()),
                },
            };
        }
        match op {
            "neg" | "-" | "*" | "/" | "%" => Ok(Ty::Int(None, None)),
            "not" | "and" | "or" | "==" | "!=" | "<" | "<=" | ">" | ">=" | "forall_b"
            | "exists_b" => Ok(Ty::Bool),
            "+" => {
                if self.expr_type(&x.1[0], types)? == Ty::Text {
                    Ok(Ty::Text)
                } else {
                    Ok(Ty::Int(None, None))
                }
            }
            "if" => match self.expr_type(&x.1[1], types) {
                Ok(t) => Ok(t),
                Err(_) => self.expr_type(&x.1[2], types),
            },
            op if is_index_op(op) => match self.expr_type(&x.1[0], types)? {
                Ty::Array(elem) | Ty::Slice(elem) | Ty::List(elem) => Ok(*elem),
                Ty::Text => Ok(Ty::Text),
                _ => Err("codegen: index expects an array or slice".into()),
            },
            "field" => {
                let base = self.expr_type(&x.1[0], types)?;
                let Ty::Record(name) = base else {
                    return Err("codegen: field access expects a record".into());
                };
                let field = &x.1[1].0;
                let fields = self
                    .layout
                    .record_fields
                    .get(&name)
                    .ok_or_else(|| format!("codegen: unknown record {name}"))?;
                let (_, ty) = fields
                    .iter()
                    .find(|(n, _)| n == field)
                    .ok_or_else(|| format!("codegen: unknown field {field} in {name}"))?;
                Ok(ty.clone())
            }
            "record_update" => self.expr_type(&x.1[0], types),
            "some" => Ok(Ty::Option(Box::new(self.expr_type(&x.1[0], types)?))),
            "option_none" | "ok" | "err" => {
                Err(format!("codegen: cannot infer type of {op}").into())
            }
            "match" => {
                let scrut_ty = self.expr_type(&x.1[0], types)?;
                let variants = self.variants_of(&scrut_ty)?;
                for arm in &x.1[1..] {
                    let rest = arm
                        .0
                        .strip_prefix("arm:")
                        .ok_or("codegen: malformed match arm")?;
                    let (variant, pats_text) =
                        rest.split_once(':').ok_or("codegen: malformed match arm")?;
                    if variant == "_" {
                        return self.expr_type(&arm.1[0], types);
                    }
                    if let Some((_, payload)) = variants.iter().find(|(v, _)| v == variant) {
                        let pats: Vec<&str> = if pats_text.is_empty() {
                            vec![]
                        } else {
                            pats_text.split(',').collect()
                        };
                        if pats.len() == payload.len() {
                            let mut inner_types = types.clone();
                            for (pat, pty) in pats.iter().zip(payload) {
                                inner_types.insert((*pat).into(), pty.clone());
                            }
                            return self.expr_type(&arm.1[0], &inner_types);
                        }
                    }
                }
                Err("codegen: cannot infer match type".into())
            }
            s if s.starts_with("record_new:") => Ok(Ty::Record(s["record_new:".len()..].into())),
            s if s.starts_with("enum_new:") => {
                let rest = &s["enum_new:".len()..];
                let (name, _) = rest
                    .split_once(':')
                    .ok_or("codegen: malformed enum constructor")?;
                Ok(Ty::Enum(name.into()))
            }
            s if s.starts_with('@') => {
                let name = &s[1..];
                self.func_types
                    .get(name)
                    .cloned()
                    .ok_or_else(|| format!("codegen: unknown function {name}").into())
            }
            _ => Err(format!("codegen: cannot infer type of expression {op}").into()),
        }
    }

    fn emit(
        &mut self,
        b: &mut FunctionBuilder,
        x: &E,
        vals: &Map<String, Value>,
        types: &Map<String, Ty>,
    ) -> R<Value> {
        let (op, node_id) = split_node_id(x.0.as_str());
        if op == "true" {
            return Ok(b.ins().iconst(I64, 1));
        }
        if op == "false" {
            return Ok(b.ins().iconst(I64, 0));
        }
        if op == "text_lit" {
            let content = &x.1.first().ok_or("codegen: malformed text literal")?.0;
            let id = *self
                .literals
                .get(content)
                .ok_or_else(|| format!("codegen: unknown text literal {content:?}"))?;
            let id_val = b.ins().iconst(I64, id as i64);
            return Ok(self.call_rt(b, self.rt.text_literal, &[id_val]));
        }
        if x.0.starts_with("@typed:") {
            if x.1.len() != 1 {
                return Err("codegen: malformed typed expression".into());
            }
            return self.emit(b, &x.1[0], vals, types);
        }
        if op == "option_none" {
            let zero = b.ins().iconst(I64, 0);
            return Ok(self.call_rt(b, self.rt.make_none, &[zero]));
        }
        if (op == "some" || op == "ok" || op == "err") && x.1.len() == 1 {
            let value = self.emit(b, &x.1[0], vals, types)?;
            let id = match op {
                "some" => self.rt.make_some,
                "ok" => self.rt.make_ok,
                _ => self.rt.make_err,
            };
            return Ok(self.call_rt(b, id, &[value]));
        }
        if x.1.is_empty()
            && !op.starts_with("record_new:")
            && !op.starts_with("enum_new:")
            && !op.starts_with('@')
        {
            if let Ok(n) = op.parse::<N>() {
                return Ok(self.literal(b, &n));
            }
            return vals
                .get(op)
                .copied()
                .ok_or_else(|| format!("codegen: unknown value {op}").into());
        }
        if op == "move" {
            if x.1.len() != 1 {
                return Err("codegen: move expects one argument".into());
            }
            return self.emit(b, &x.1[0], vals, types);
        }
        if let Some(bfn) = op
            .strip_prefix('@')
            .and_then(crate::registry::builtin_fn_id)
        {
            use crate::registry::BuiltinFn as B;
            return match bfn {
                B::Old => Err("codegen: old is not executable".into()),
                B::ToOwned => {
                    if x.1.len() != 1 {
                        return Err("codegen: to_owned expects one argument".into());
                    }
                    let ty = self.expr_type(&x.1[0], types)?;
                    let desc = self.layout.desc_id(&ty)? as i64;
                    let value = self.emit(b, &x.1[0], vals, types)?;
                    let desc_val = b.ins().iconst(I64, desc);
                    Ok(self.call_rt(b, self.rt.deep_copy, &[desc_val, value]))
                }
                B::Length => {
                    if x.1.len() != 1 {
                        return Err("codegen: length expects one argument".into());
                    }
                    let ty = self.expr_type(&x.1[0], types)?;
                    let value = self.emit(b, &x.1[0], vals, types)?;
                    let id = if ty == Ty::Text {
                        self.rt.text_len
                    } else if ty == Ty::Bytes {
                        self.rt.bytes_len
                    } else {
                        self.rt.array_len
                    };
                    Ok(self.call_rt(b, id, &[value]))
                }
                B::Slice => {
                    if x.1.len() != 3 {
                        return Err("codegen: slice expects value and two indices".into());
                    }
                    let ty = self.expr_type(&x.1[0], types)?;
                    let base = self.emit(b, &x.1[0], vals, types)?;
                    let lo = self.emit(b, &x.1[1], vals, types)?;
                    let hi = self.emit(b, &x.1[2], vals, types)?;
                    let elided = self.take_guard(node_id, ProofKind::SliceRange);
                    let id = if ty == Ty::Text {
                        if elided {
                            self.rt.text_slice_unchecked
                        } else {
                            self.rt.text_slice
                        }
                    } else if ty == Ty::Bytes {
                        if elided {
                            self.rt.bytes_slice_unchecked
                        } else {
                            self.rt.bytes_slice
                        }
                    } else if elided {
                        self.rt.array_slice_unchecked
                    } else {
                        self.rt.array_slice
                    };
                    Ok(self.call_rt(b, id, &[base, lo, hi]))
                }
                B::StartsWith => {
                    let a = self.emit(b, &x.1[0], vals, types)?;
                    let c = self.emit(b, &x.1[1], vals, types)?;
                    Ok(self.call_rt(b, self.rt.starts_with, &[a, c]))
                }
                B::Concat => {
                    let ty = self.expr_type(&x.1[0], types)?;
                    let a = self.emit(b, &x.1[0], vals, types)?;
                    let c = self.emit(b, &x.1[1], vals, types)?;
                    let id = if ty == Ty::Bytes {
                        self.rt.bytes_concat
                    } else {
                        self.rt.text_concat
                    };
                    Ok(self.call_rt(b, id, &[a, c]))
                }
                B::Trim => {
                    let a = self.emit(b, &x.1[0], vals, types)?;
                    Ok(self.call_rt(b, self.rt.trim, &[a]))
                }
                B::IntToText => {
                    let a = self.emit(b, &x.1[0], vals, types)?;
                    Ok(self.call_rt(b, self.rt.int_to_text, &[a]))
                }
                B::ParseInt => {
                    let a = self.emit(b, &x.1[0], vals, types)?;
                    Ok(self.call_rt(b, self.rt.parse_int, &[a]))
                }
                B::ParseBool => {
                    let a = self.emit(b, &x.1[0], vals, types)?;
                    Ok(self.call_rt(b, self.rt.parse_bool, &[a]))
                }
                B::TextIndexOf => {
                    let a = self.emit(b, &x.1[0], vals, types)?;
                    let c = self.emit(b, &x.1[1], vals, types)?;
                    Ok(self.call_rt(b, self.rt.text_index_of, &[a, c]))
                }
                B::EndsWith => {
                    let a = self.emit(b, &x.1[0], vals, types)?;
                    let c = self.emit(b, &x.1[1], vals, types)?;
                    Ok(self.call_rt(b, self.rt.ends_with, &[a, c]))
                }
                B::Split => {
                    let a = self.emit(b, &x.1[0], vals, types)?;
                    let c = self.emit(b, &x.1[1], vals, types)?;
                    Ok(self.call_rt(b, self.rt.text_split, &[a, c]))
                }
                B::Join => {
                    let a = self.emit(b, &x.1[0], vals, types)?;
                    let c = self.emit(b, &x.1[1], vals, types)?;
                    Ok(self.call_rt(b, self.rt.text_join, &[a, c]))
                }
                B::ListEmpty => Ok(self.call_rt(b, self.rt.list_empty, &[])),
                B::ListSingleton => {
                    let a = self.emit(b, &x.1[0], vals, types)?;
                    Ok(self.call_rt(b, self.rt.list_singleton, &[a]))
                }
                B::ListPrepend => {
                    let a = self.emit(b, &x.1[0], vals, types)?;
                    let xs = self.emit(b, &x.1[1], vals, types)?;
                    Ok(self.call_rt(b, self.rt.list_prepend, &[a, xs]))
                }
                B::ListAppend => {
                    let a = self.emit(b, &x.1[0], vals, types)?;
                    let xs = self.emit(b, &x.1[1], vals, types)?;
                    Ok(self.call_rt(b, self.rt.list_append, &[a, xs]))
                }
                B::ListHead | B::ListTail | B::ListReverse => {
                    let xs = self.emit(b, &x.1[0], vals, types)?;
                    let id = match bfn {
                        B::ListHead => self.rt.list_head,
                        B::ListTail => self.rt.list_tail,
                        _ => self.rt.list_reverse,
                    };
                    Ok(self.call_rt(b, id, &[xs]))
                }
                B::ListSlice => {
                    if x.1.len() != 3 {
                        return Err("codegen: list_slice expects three arguments".into());
                    }
                    let xs = self.emit(b, &x.1[0], vals, types)?;
                    let lo = self.emit(b, &x.1[1], vals, types)?;
                    let hi = self.emit(b, &x.1[2], vals, types)?;
                    let elided = self.take_guard(node_id, ProofKind::SliceRange);
                    let id = if elided {
                        self.rt.list_slice_unchecked
                    } else {
                        self.rt.list_slice
                    };
                    Ok(self.call_rt(b, id, &[xs, lo, hi]))
                }
                B::ListContains | B::ListIndexOf => {
                    let xs = self.emit(b, &x.1[0], vals, types)?;
                    let item = self.emit(b, &x.1[1], vals, types)?;
                    let elem_ty = match self.expr_type(&x.1[0], types)? {
                        Ty::List(elem) => *elem,
                        _ => return Err("codegen: list lookup expects a List".into()),
                    };
                    let desc = self.type_desc(&elem_ty)?;
                    let desc_val = b.ins().iconst(I64, desc as i64);
                    let id = if bfn == B::ListContains {
                        self.rt.list_contains
                    } else {
                        self.rt.list_index_of
                    };
                    Ok(self.call_rt(b, id, &[xs, item, desc_val]))
                }
                B::ListInsert => {
                    let xs = self.emit(b, &x.1[0], vals, types)?;
                    let idx = self.emit(b, &x.1[1], vals, types)?;
                    let item = self.emit(b, &x.1[2], vals, types)?;
                    Ok(self.call_rt(b, self.rt.list_insert, &[xs, idx, item]))
                }
                B::ListRemove => {
                    let xs = self.emit(b, &x.1[0], vals, types)?;
                    let idx = self.emit(b, &x.1[1], vals, types)?;
                    Ok(self.call_rt(b, self.rt.list_remove, &[xs, idx]))
                }
                B::ListSort => {
                    let xs = self.emit(b, &x.1[0], vals, types)?;
                    let elem_ty = match self.expr_type(&x.1[0], types)? {
                        Ty::List(elem) => *elem,
                        _ => return Err("codegen: list_sort expects a List".into()),
                    };
                    let desc = self.type_desc(&elem_ty)?;
                    let desc_val = b.ins().iconst(I64, desc as i64);
                    Ok(self.call_rt(b, self.rt.list_sort, &[xs, desc_val]))
                }
                B::ArrayToList | B::ListToArray => {
                    let xs = self.emit(b, &x.1[0], vals, types)?;
                    let id = if bfn == B::ArrayToList {
                        self.rt.array_to_list
                    } else {
                        self.rt.list_to_array
                    };
                    Ok(self.call_rt(b, id, &[xs]))
                }
                B::MapEmpty => Ok(self.call_rt(b, self.rt.map_empty, &[])),
                B::MapPut => {
                    let m = self.emit(b, &x.1[0], vals, types)?;
                    let k = self.emit(b, &x.1[1], vals, types)?;
                    let v = self.emit(b, &x.1[2], vals, types)?;
                    let key_ty = self.expr_type(&x.1[1], types)?;
                    let desc = self.key_desc(&key_ty)?;
                    let desc_val = b.ins().iconst(I64, desc as i64);
                    Ok(self.call_rt(b, self.rt.map_put, &[m, k, v, desc_val]))
                }
                B::MapGet | B::MapContains | B::MapRemove => {
                    let m = self.emit(b, &x.1[0], vals, types)?;
                    let k = self.emit(b, &x.1[1], vals, types)?;
                    let key_ty = self.expr_type(&x.1[1], types)?;
                    let desc = self.key_desc(&key_ty)?;
                    let desc_val = b.ins().iconst(I64, desc as i64);
                    let id = match bfn {
                        B::MapGet => self.rt.map_get,
                        B::MapContains => self.rt.map_contains,
                        _ => self.rt.map_remove,
                    };
                    Ok(self.call_rt(b, id, &[m, k, desc_val]))
                }
                B::MapSize => {
                    let m = self.emit(b, &x.1[0], vals, types)?;
                    Ok(self.call_rt(b, self.rt.map_size, &[m]))
                }
                B::MapKeys | B::MapValues => {
                    let m = self.emit(b, &x.1[0], vals, types)?;
                    let id = if bfn == B::MapKeys {
                        self.rt.map_keys
                    } else {
                        self.rt.map_values
                    };
                    Ok(self.call_rt(b, id, &[m]))
                }
                B::MapMerge => {
                    let a = self.emit(b, &x.1[0], vals, types)?;
                    let c = self.emit(b, &x.1[1], vals, types)?;
                    let key_ty = match self.expr_type(&x.1[0], types)? {
                        Ty::Map(key, _) => *key,
                        _ => return Err("codegen: map_merge expects Maps".into()),
                    };
                    let desc = self.key_desc(&key_ty)?;
                    let desc_val = b.ins().iconst(I64, desc as i64);
                    Ok(self.call_rt(b, self.rt.map_merge, &[a, c, desc_val]))
                }
                B::SetEmpty => Ok(self.call_rt(b, self.rt.set_empty, &[])),
                B::SetInsert | B::SetRemove => {
                    let s = self.emit(b, &x.1[0], vals, types)?;
                    let k = self.emit(b, &x.1[1], vals, types)?;
                    let elem_ty = self.expr_type(&x.1[1], types)?;
                    let desc = self.key_desc(&elem_ty)?;
                    let desc_val = b.ins().iconst(I64, desc as i64);
                    let id = if bfn == B::SetInsert {
                        self.rt.set_insert
                    } else {
                        self.rt.set_remove
                    };
                    Ok(self.call_rt(b, id, &[s, k, desc_val]))
                }
                B::SetContains => {
                    let s = self.emit(b, &x.1[0], vals, types)?;
                    let k = self.emit(b, &x.1[1], vals, types)?;
                    let elem_ty = self.expr_type(&x.1[1], types)?;
                    let desc = self.key_desc(&elem_ty)?;
                    let desc_val = b.ins().iconst(I64, desc as i64);
                    Ok(self.call_rt(b, self.rt.set_contains, &[s, k, desc_val]))
                }
                B::SetSize => {
                    let s = self.emit(b, &x.1[0], vals, types)?;
                    Ok(self.call_rt(b, self.rt.set_size, &[s]))
                }
                B::JsonParse => {
                    let a = self.emit(b, &x.1[0], vals, types)?;
                    Ok(self.call_rt(b, self.rt.json_parse, &[a]))
                }
                B::JsonEncode => {
                    let a = self.emit(b, &x.1[0], vals, types)?;
                    Ok(self.call_rt(b, self.rt.json_encode, &[a]))
                }
                B::JsonDecimal => {
                    let a = self.emit(b, &x.1[0], vals, types)?;
                    Ok(self.call_rt(b, self.rt.json_decimal, &[a]))
                }
                B::JsonDecimalText => {
                    let a = self.emit(b, &x.1[0], vals, types)?;
                    Ok(self.call_rt(b, self.rt.json_decimal_text, &[a]))
                }
                B::TextToBytes => {
                    let a = self.emit(b, &x.1[0], vals, types)?;
                    Ok(self.call_rt(b, self.rt.text_to_bytes, &[a]))
                }
                B::BytesToText => {
                    let a = self.emit(b, &x.1[0], vals, types)?;
                    Ok(self.call_rt(b, self.rt.bytes_to_text, &[a]))
                }
                B::BytesToHex => {
                    let a = self.emit(b, &x.1[0], vals, types)?;
                    Ok(self.call_rt(b, self.rt.bytes_to_hex, &[a]))
                }
                B::BytesFromHex => {
                    let a = self.emit(b, &x.1[0], vals, types)?;
                    Ok(self.call_rt(b, self.rt.bytes_from_hex, &[a]))
                }
                B::BytesToBase64 => {
                    let a = self.emit(b, &x.1[0], vals, types)?;
                    Ok(self.call_rt(b, self.rt.bytes_to_base64, &[a]))
                }
                B::BytesFromBase64 => {
                    let a = self.emit(b, &x.1[0], vals, types)?;
                    Ok(self.call_rt(b, self.rt.bytes_from_base64, &[a]))
                }
                B::PercentEncode => {
                    let a = self.emit(b, &x.1[0], vals, types)?;
                    Ok(self.call_rt(b, self.rt.percent_encode, &[a]))
                }
                B::PercentDecode => {
                    let a = self.emit(b, &x.1[0], vals, types)?;
                    Ok(self.call_rt(b, self.rt.percent_decode, &[a]))
                }
                B::UrlParse => {
                    let a = self.emit(b, &x.1[0], vals, types)?;
                    Ok(self.call_rt(b, self.rt.url_parse, &[a]))
                }
                B::UrlFormat => {
                    let a = self.emit(b, &x.1[0], vals, types)?;
                    Ok(self.call_rt(b, self.rt.url_format, &[a]))
                }
                B::UrlParseQuery => {
                    let a = self.emit(b, &x.1[0], vals, types)?;
                    Ok(self.call_rt(b, self.rt.url_parse_query, &[a]))
                }
                B::UrlFormatQuery => {
                    let a = self.emit(b, &x.1[0], vals, types)?;
                    Ok(self.call_rt(b, self.rt.url_format_query, &[a]))
                }
                B::HttpParseRequest => {
                    let a = self.emit(b, &x.1[0], vals, types)?;
                    Ok(self.call_rt(b, self.rt.http_parse_request, &[a]))
                }
                B::HttpFormatRequest => {
                    let a = self.emit(b, &x.1[0], vals, types)?;
                    Ok(self.call_rt(b, self.rt.http_format_request, &[a]))
                }
                B::HttpParseResponse => {
                    let a = self.emit(b, &x.1[0], vals, types)?;
                    Ok(self.call_rt(b, self.rt.http_parse_response, &[a]))
                }
                B::HttpFormatResponse => {
                    let a = self.emit(b, &x.1[0], vals, types)?;
                    Ok(self.call_rt(b, self.rt.http_format_response, &[a]))
                }
                B::HttpHeaderGet => {
                    let m = self.emit(b, &x.1[0], vals, types)?;
                    let n = self.emit(b, &x.1[1], vals, types)?;
                    Ok(self.call_rt(b, self.rt.http_header_get, &[m, n]))
                }
                B::HttpHeaderPut => {
                    let m = self.emit(b, &x.1[0], vals, types)?;
                    let n = self.emit(b, &x.1[1], vals, types)?;
                    let v = self.emit(b, &x.1[2], vals, types)?;
                    Ok(self.call_rt(b, self.rt.http_header_put, &[m, n, v]))
                }
                B::HttpHeaderRemove => {
                    let m = self.emit(b, &x.1[0], vals, types)?;
                    let n = self.emit(b, &x.1[1], vals, types)?;
                    Ok(self.call_rt(b, self.rt.http_header_remove, &[m, n]))
                }
            };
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
            op if is_index_op(op) => {
                if x.1.len() != 2 {
                    return Err("codegen: index expects two arguments".into());
                }
                let base_ty = self.expr_type(&x.1[0], types)?;
                let array = self.emit(b, &x.1[0], vals, types)?;
                let index = self.emit(b, &x.1[1], vals, types)?;
                if matches!(base_ty, Ty::Array(_) | Ty::Slice(_))
                    && self.take_guard(node_id, ProofKind::BoundsRead)
                {
                    return Ok(self.emit_proven_index_load(b, array, index));
                }
                Ok(self.call_rt(b, self.rt.array_get, &[array, index]))
            }
            "field" => {
                if x.1.len() != 2 || !x.1[1].1.is_empty() {
                    return Err("codegen: malformed field access".into());
                }
                let base_ty = self.expr_type(&x.1[0], types)?;
                let Ty::Record(name) = base_ty else {
                    return Err("codegen: field access expects a record".into());
                };
                let fields = self
                    .layout
                    .record_fields
                    .get(&name)
                    .ok_or_else(|| format!("codegen: unknown record {name}"))?;
                let field = &x.1[1].0;
                let index = fields
                    .iter()
                    .position(|(n, _)| n == field)
                    .ok_or_else(|| format!("codegen: unknown field {field} in {name}"))?;
                let base = self.emit(b, &x.1[0], vals, types)?;
                let mem = MemFlagsData::trusted();
                Ok(b.ins().load(I64, mem, base, (index * 8) as i32))
            }
            _ if op.starts_with("record_new:") => {
                let name = &op["record_new:".len()..];
                let fields = self
                    .layout
                    .record_fields
                    .get(name)
                    .cloned()
                    .ok_or_else(|| format!("codegen: unknown record {name}"))?;
                let mut source_fields: Map<String, &E> = Map::new();
                for pair in x.1.chunks(2) {
                    if pair.len() == 2 && pair[0].1.is_empty() {
                        source_fields.insert(pair[0].0.clone(), &pair[1]);
                    }
                }
                let mut field_vals = vec![];
                for (field, _) in &fields {
                    let expr = source_fields
                        .get(field)
                        .ok_or_else(|| format!("codegen: missing field {field}"))?;
                    field_vals.push(self.emit(b, expr, vals, types)?);
                }
                let bytes = b.ins().iconst(I64, (fields.len() * 8).max(8) as i64);
                let ptr = self.call_rt(b, self.rt.alloc, &[bytes]);
                let mem = MemFlagsData::trusted();
                for (i, value) in field_vals.iter().enumerate() {
                    b.ins().store(mem, *value, ptr, (i * 8) as i32);
                }
                Ok(ptr)
            }
            "record_update" => {
                if x.1.is_empty() || !(x.1.len() - 1).is_multiple_of(2) {
                    return Err("codegen: malformed record update".into());
                }
                let base_ty = self.expr_type(&x.1[0], types)?;
                let Ty::Record(name) = base_ty else {
                    return Err("codegen: record update expects a record".into());
                };
                let fields = self
                    .layout
                    .record_fields
                    .get(&name)
                    .cloned()
                    .ok_or_else(|| format!("codegen: unknown record {name}"))?;
                let mut source_fields: Map<String, &E> = Map::new();
                for pair in x.1[1..].chunks(2) {
                    if pair.len() == 2 && pair[0].1.is_empty() {
                        source_fields.insert(pair[0].0.clone(), &pair[1]);
                    }
                }
                let base = self.emit(b, &x.1[0], vals, types)?;
                let mem = MemFlagsData::trusted();
                let mut field_vals = vec![];
                for (i, (field, _)) in fields.iter().enumerate() {
                    if let Some(expr) = source_fields.get(field) {
                        field_vals.push(self.emit(b, expr, vals, types)?);
                    } else {
                        let value = b.ins().load(I64, mem, base, (i * 8) as i32);
                        field_vals.push(value);
                    }
                }
                let bytes = b.ins().iconst(I64, (fields.len() * 8).max(8) as i64);
                let ptr = self.call_rt(b, self.rt.alloc, &[bytes]);
                for (i, value) in field_vals.iter().enumerate() {
                    b.ins().store(mem, *value, ptr, (i * 8) as i32);
                }
                Ok(ptr)
            }
            _ if op.starts_with("enum_new:") => {
                let rest = &op["enum_new:".len()..];
                let (name, variant) = rest
                    .split_once(':')
                    .ok_or("codegen: malformed enum constructor")?;
                let variants = self
                    .layout
                    .enum_variants
                    .get(name)
                    .ok_or_else(|| format!("codegen: unknown enum {name}"))?;
                let (tag, payload) = variants
                    .iter()
                    .enumerate()
                    .find(|(_, (v, _))| v == variant)
                    .map(|(i, (_, p))| (i, p.len()))
                    .ok_or_else(|| format!("codegen: unknown variant {variant}"))?;
                let mut values = vec![];
                for arg in &x.1 {
                    values.push(self.emit(b, arg, vals, types)?);
                }
                if values.len() != payload {
                    return Err("codegen: wrong enum payload arity".into());
                }
                let bytes = b.ins().iconst(I64, ((1 + payload) * 8) as i64);
                let ptr = self.call_rt(b, self.rt.alloc, &[bytes]);
                let mem = MemFlagsData::trusted();
                let tag_val = b.ins().iconst(I64, tag as i64);
                b.ins().store(mem, tag_val, ptr, 0);
                for (i, value) in values.iter().enumerate() {
                    b.ins().store(mem, *value, ptr, ((1 + i) * 8) as i32);
                }
                Ok(ptr)
            }
            "match" => {
                if x.1.len() < 2 {
                    return Err("codegen: malformed match".into());
                }
                let scrut_ty = self.expr_type(&x.1[0], types)?;
                let variants_decl = self.variants_of(&scrut_ty)?;
                let scrutinee = self.emit(b, &x.1[0], vals, types)?;
                let mem = MemFlagsData::trusted();
                let tag = b.ins().load(I64, mem, scrutinee, 0);
                let arms = &x.1[1..];
                let done = b.create_block();
                b.append_block_param(done, I64);
                let mut arm_blocks = vec![];
                for _ in arms {
                    arm_blocks.push(b.create_block());
                }
                let mut arm_tags = vec![];
                for arm in arms {
                    let rest = arm
                        .0
                        .strip_prefix("arm:")
                        .ok_or("codegen: malformed match arm")?;
                    let (variant, _) = rest.split_once(':').ok_or("codegen: malformed arm")?;
                    let tag_idx = if variant == "_" {
                        0
                    } else {
                        match &scrut_ty {
                            Ty::Option(_) => match variant {
                                "Some" => 1,
                                "None" => 0,
                                _ => {
                                    return Err(
                                        format!("codegen: unknown variant {variant}").into()
                                    );
                                }
                            },
                            Ty::Result(..) => match variant {
                                "Ok" => 0,
                                "Err" => 1,
                                _ => {
                                    return Err(
                                        format!("codegen: unknown variant {variant}").into()
                                    );
                                }
                            },
                            Ty::Enum(name) => self
                                .layout
                                .enum_variants
                                .get(name)
                                .and_then(|vs| vs.iter().position(|(v, _)| v == variant))
                                .ok_or_else(|| format!("codegen: unknown variant {variant}"))?,
                            _ => return Err("codegen: match expects an enum".into()),
                        }
                    };
                    arm_tags.push(tag_idx);
                }
                for (i, arm) in arms.iter().enumerate() {
                    let _ = arm;
                    if i + 1 < arms.len() {
                        let next = b.create_block();
                        let idx_val = b.ins().iconst(I64, arm_tags[i] as i64);
                        let cond = b.ins().icmp(IntCC::Equal, tag, idx_val);
                        b.ins().brif(cond, arm_blocks[i], &[], next, &[]);
                        b.switch_to_block(next);
                    } else {
                        b.ins().jump(arm_blocks[i], &[]);
                    }
                }
                for (i, arm) in arms.iter().enumerate() {
                    b.switch_to_block(arm_blocks[i]);
                    let rest = arm
                        .0
                        .strip_prefix("arm:")
                        .ok_or("codegen: malformed match arm")?;
                    let (variant, pats_text) =
                        rest.split_once(':').ok_or("codegen: malformed arm")?;
                    let payload: Vec<Ty> = if variant == "_" {
                        vec![]
                    } else {
                        variants_decl
                            .iter()
                            .find(|(v, _)| v == variant)
                            .map(|(_, payload)| payload.clone())
                            .ok_or_else(|| format!("codegen: unknown variant {variant}"))?
                    };
                    let pats: Vec<&str> = if pats_text.is_empty() {
                        vec![]
                    } else {
                        pats_text.split(',').collect()
                    };
                    let mut inner = vals.clone();
                    let mut inner_types = types.clone();
                    for (k, pat) in pats.iter().enumerate() {
                        let value = b.ins().load(I64, mem, scrutinee, ((1 + k) * 8) as i32);
                        inner.insert((*pat).to_string(), value);
                        if let Some(pty) = payload.get(k) {
                            inner_types.insert((*pat).to_string(), pty.clone());
                        }
                    }
                    let value = self.emit(b, &arm.1[0], &inner, &inner_types)?;
                    b.ins().jump(done, &[value.into()]);
                }
                b.switch_to_block(done);
                Ok(b.block_params(done)[0])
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
                inner_vals.insert(var.clone(), cur);
                let mut inner_types = types.clone();
                inner_types.insert(var, Ty::Int(None, None));
                let holds = self.emit(b, &x.1[3], &inner_vals, &inner_types)?;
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
                if self.take_guard(node_id, ProofKind::ShortNeg) {
                    let value = self.decode_small(b, a);
                    let negated = b.ins().ineg(value);
                    return Ok(self.encode_small_value(b, negated));
                }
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
            "==" | "!=" => {
                let lty = match self.expr_type(&x.1[0], types) {
                    Ok(ty) => ty,
                    Err(_) => self.expr_type(&x.1[1], types)?,
                };
                let a = self.emit(b, &x.1[0], vals, types)?;
                let c = self.emit(b, &x.1[1], vals, types)?;
                if lty == Ty::Bool {
                    let cc = if op == "==" {
                        IntCC::Equal
                    } else {
                        IntCC::NotEqual
                    };
                    let flag = b.ins().icmp(cc, a, c);
                    Ok(b.ins().uextend(I64, flag))
                } else if lty == Ty::Text {
                    let id = if op == "==" {
                        self.rt.text_eq
                    } else {
                        self.rt.text_ne
                    };
                    Ok(self.call_rt(b, id, &[a, c]))
                } else if lty == Ty::Bytes {
                    let id = if op == "==" {
                        self.rt.bytes_eq
                    } else {
                        self.rt.bytes_ne
                    };
                    Ok(self.call_rt(b, id, &[a, c]))
                } else if matches!(lty, Ty::Int(..)) {
                    Ok(self.emit_short_cmp(b, op, a, c, node_id))
                } else {
                    let desc = self.layout.desc_id(&lty)? as i64;
                    let desc_val = b.ins().iconst(I64, desc);
                    let eq = self.call_rt(b, self.rt.deep_eq, &[desc_val, a, c]);
                    if op == "==" {
                        Ok(eq)
                    } else {
                        let zero = b.ins().iconst(I64, 0);
                        let flag = b.ins().icmp(IntCC::Equal, eq, zero);
                        Ok(b.ins().uextend(I64, flag))
                    }
                }
            }
            "<" | "<=" | ">" | ">=" => {
                let lty = match self.expr_type(&x.1[0], types) {
                    Ok(ty) => ty,
                    Err(_) => self.expr_type(&x.1[1], types)?,
                };
                let a = self.emit(b, &x.1[0], vals, types)?;
                let c = self.emit(b, &x.1[1], vals, types)?;
                if lty == Ty::Text {
                    let id = match op {
                        "<" => self.rt.text_lt,
                        "<=" => self.rt.text_le,
                        ">" => self.rt.text_gt,
                        _ => self.rt.text_ge,
                    };
                    return Ok(self.call_rt(b, id, &[a, c]));
                }
                if matches!(lty, Ty::Int(..)) {
                    return Ok(self.emit_short_cmp(b, op, a, c, node_id));
                }
                let desc = self.layout.desc_id(&lty)? as i64;
                let desc_val = b.ins().iconst(I64, desc);
                let ord = self.call_rt(b, self.rt.deep_cmp, &[desc_val, a, c]);
                let zero = b.ins().iconst(I64, 0);
                let cc = match op {
                    "<" => IntCC::SignedLessThan,
                    "<=" => IntCC::SignedLessThanOrEqual,
                    ">" => IntCC::SignedGreaterThan,
                    _ => IntCC::SignedGreaterThanOrEqual,
                };
                let flag = b.ins().icmp(cc, ord, zero);
                Ok(b.ins().uextend(I64, flag))
            }
            "+" | "-" | "*" | "/" | "%" => {
                let lty = self.expr_type(&x.1[0], types)?;
                let a = self.emit(b, &x.1[0], vals, types)?;
                let c = self.emit(b, &x.1[1], vals, types)?;
                if op == "+" && lty == Ty::Text {
                    return Ok(self.call_rt(b, self.rt.text_concat, &[a, c]));
                }
                if matches!(lty, Ty::Int(..)) {
                    return Ok(self.emit_short_arith(b, op, a, c, node_id));
                }
                let id = match op {
                    "+" => self.rt.add,
                    "-" => self.rt.sub,
                    "*" => self.rt.mul,
                    "/" => self.rt.div,
                    "%" => self.rt.rem,
                    _ => unreachable!(),
                };
                Ok(self.call_rt(b, id, &[a, c]))
            }
            _ => Err(format!("codegen: unsupported expression {op}").into()),
        }
    }
}

fn dump_clif(ctx: &Context, name: &str) {
    let Ok(dir) = std::env::var("AXIOM_DUMP_CLIF") else {
        return;
    };
    if dir.is_empty() {
        return;
    }
    let safe: String = name
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' || c == '-' {
                c
            } else {
                '_'
            }
        })
        .collect();
    let _ = std::fs::create_dir_all(&dir);
    let _ = std::fs::write(
        std::path::Path::new(&dir).join(format!("{safe}.clif")),
        format!("{}\n", ctx.func.display()),
    );
}

#[allow(clippy::too_many_arguments)]
fn define_function(
    module: &mut ObjectModule,
    rt: &Runtime,
    func_ids: &Map<String, FuncId>,
    func_types: &Map<String, Ty>,
    literals: &Map<String, usize>,
    layout: &Layout,
    proofs: &ProofSet,
    mode: ElisionMode,
    stats: &RefCell<ElisionStats>,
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
            types.insert(name.clone(), crate::imp::erase_view(ty));
        }
        let body = f.body.as_ref().ok_or("codegen: missing verified body")?;
        let value = {
            let mut cg = Cg {
                module,
                rt,
                func_ids,
                func_types,
                literals,
                layout,
                proofs,
                mode,
                stats,
                symbol: &f.name,
                task_thunks: None,
            };
            cg.emit(&mut b, body, &vals, &types)?
        };
        b.ins().return_(&[value]);
        let cfg = cg_target_config(module);
        b.seal_all_blocks();
        b.finalize(cfg);
    }
    dump_clif(&ctx, &f.name);
    module
        .define_function(id, &mut ctx)
        .map_err(|e| format!("codegen: {e}"))?;
    Ok(())
}

fn cg_target_config(module: &ObjectModule) -> cranelift_codegen::isa::TargetFrontendConfig {
    module.target_config()
}

#[allow(clippy::too_many_arguments)]
fn define_entry(
    module: &mut ObjectModule,
    rt: &Runtime,
    func_ids: &Map<String, FuncId>,
    func_types: &Map<String, Ty>,
    literals: &Map<String, usize>,
    layout: &Layout,
    proofs: &ProofSet,
    mode: ElisionMode,
    stats: &RefCell<ElisionStats>,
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
            types.insert(name.clone(), crate::imp::erase_view(ty));
        }
        let mut domain_ok = b.ins().iconst(I64, 1);
        {
            let mut cg = Cg {
                module,
                rt,
                func_ids,
                func_types,
                literals,
                layout,
                proofs,
                mode,
                stats,
                symbol: &f.name,
                task_thunks: None,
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
    dump_clif(&ctx, &format!("__entry_fun_{}", f.name));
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

#[derive(Clone)]
struct LoopCtx {
    exit_cleanup: Block,
    next_block: Block,
}

fn collect_loop_modified(
    stmts: &[Stmt],
    types: &Map<String, Ty>,
    layout: &Layout,
    vars: &mut BTreeSet<String>,
    arrays: &mut BTreeSet<String>,
) {
    for stmt in stmts {
        match stmt {
            Stmt::Assign { name, .. } => {
                if types.contains_key(name) {
                    vars.insert(name.clone());
                }
            }
            Stmt::Call { proc, args, mode } => {
                if let CallMode::Assign { name } = mode
                    && types.contains_key(name)
                {
                    vars.insert(name.clone());
                }
                if let Some(indices) = layout.proc_modifies.get(proc) {
                    for idx in indices {
                        if let Some(arg) = args.get(*idx)
                            && arg.1.is_empty()
                            && types.get(&arg.0).is_some_and(Ty::array)
                        {
                            arrays.insert(arg.0.clone());
                        }
                    }
                }
            }
            Stmt::IndexAssign { array, .. } => {
                if types.get(array).is_some_and(Ty::array) {
                    arrays.insert(array.clone());
                }
            }
            Stmt::If {
                then_body,
                else_body,
                ..
            } => {
                collect_loop_modified(then_body, types, layout, vars, arrays);
                collect_loop_modified(else_body, types, layout, vars, arrays);
            }
            Stmt::While { body, .. } | Stmt::Block(body) => {
                collect_loop_modified(body, types, layout, vars, arrays);
            }
            _ => {}
        }
    }
}

fn emit_copy_cycle(
    b: &mut FunctionBuilder,
    cg: &mut Cg,
    vars: &Map<String, Variable>,
    carried: &[(String, Ty)],
    arrays: &[(String, Ty)],
) -> R<()> {
    for (name, ty) in carried {
        let Some(var) = vars.get(name) else {
            continue;
        };
        let old = b.use_var(*var);
        let desc = cg.type_desc(ty)?;
        let desc_val = b.ins().iconst(I64, desc as i64);
        let copy = cg.call_rt(b, cg.rt.deep_copy, &[desc_val, old]);
        b.def_var(*var, copy);
    }
    for (name, elem_ty) in arrays {
        let Some(var) = vars.get(name) else {
            continue;
        };
        let ptr = b.use_var(*var);
        let desc = cg.type_desc(elem_ty)?;
        let desc_val = b.ins().iconst(I64, desc as i64);
        let _ = cg.call_rt(b, cg.rt.array_relocate, &[ptr, desc_val]);
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn emit_proc_stmts(
    b: &mut FunctionBuilder,
    cg: &mut Cg,
    stmts: &[Stmt],
    vars: &mut Map<String, Variable>,
    types: &mut Map<String, Ty>,
    loops: &mut Vec<LoopCtx>,
    ret_desc: Option<u32>,
) -> R<bool> {
    let mut terminated = false;
    for stmt in stmts {
        if terminated {
            break;
        }
        match stmt {
            Stmt::Let { name, ty, init, .. } => {
                let vals = snapshot(b, vars);
                let value = cg.emit(b, init, &vals, types)?;
                let var = b.declare_var(I64);
                b.def_var(var, value);
                vars.insert(name.clone(), var);
                types.insert(name.clone(), crate::imp::erase_view(ty));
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
                node,
            } => {
                let vals = snapshot(b, vars);
                let ptr = *vals
                    .get(array)
                    .ok_or_else(|| format!("codegen: unknown array {array}"))?;
                let idx = cg.emit(b, index, &vals, types)?;
                let val = cg.emit(b, value, &vals, types)?;
                let is_array = types
                    .get(array)
                    .is_some_and(|ty| matches!(ty, Ty::Array(_) | Ty::Slice(_)));
                if is_array && cg.take_guard((*node != 0).then_some(*node), ProofKind::BoundsWrite)
                {
                    cg.emit_proven_index_store(b, ptr, idx, val);
                } else {
                    let _ = cg.call_rt(b, cg.rt.array_set, &[ptr, idx, val]);
                }
            }
            Stmt::Assert(cond, _, node) => {
                let vals = snapshot(b, vars);
                let value = cg.emit(b, cond, &vals, types)?;
                if cg.take_guard((*node != 0).then_some(*node), ProofKind::AssertTrue) {
                    continue;
                }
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
                let desc = if value.is_some() {
                    ret_desc.map_or(u64::MAX, u64::from)
                } else {
                    u64::MAX
                };
                let desc_val = b.ins().iconst(I64, desc as i64);
                let depth = b.ins().iconst(I64, loops.len() as i64);
                let escaped = cg.call_rt(b, cg.rt.return_escape, &[desc_val, result, depth]);
                if cg.layout.has_concurrency {
                    let _ = cg.call_rt(b, cg.rt.task_scope_exit, &[]);
                }
                b.ins().return_(&[escaped]);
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
                let mut then_types = types.clone();
                let then_term = emit_proc_stmts(
                    b,
                    cg,
                    then_body,
                    &mut then_vars,
                    &mut then_types,
                    loops,
                    ret_desc,
                )?;
                if !then_term {
                    b.ins().jump(merge_block, &[]);
                }
                b.switch_to_block(else_block);
                let mut else_vars = vars.clone();
                let mut else_types = types.clone();
                let else_term = emit_proc_stmts(
                    b,
                    cg,
                    else_body,
                    &mut else_vars,
                    &mut else_types,
                    loops,
                    ret_desc,
                )?;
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
                let next_block = b.create_block();
                let exit_cleanup = b.create_block();
                let exit = b.create_block();
                let _ = cg.call_rt(b, cg.rt.loop_enter, &[]);
                b.ins().jump(header, &[]);
                b.switch_to_block(header);
                let vals = snapshot(b, vars);
                let c = cg.emit(b, cond, &vals, types)?;
                let cond = truthy(b, c);
                b.ins().brif(cond, body_block, &[], exit_cleanup, &[]);
                let mut modified_vars = BTreeSet::new();
                let mut modified_arrays = BTreeSet::new();
                collect_loop_modified(
                    body,
                    types,
                    cg.layout,
                    &mut modified_vars,
                    &mut modified_arrays,
                );
                let mut carried: Vec<(String, Ty)> = modified_vars
                    .into_iter()
                    .filter_map(|name| types.get(&name).cloned().map(|ty| (name, ty)))
                    .collect();
                carried.sort_by(|a, b| a.0.cmp(&b.0));
                let mut arrays: Vec<(String, Ty)> = modified_arrays
                    .into_iter()
                    .filter_map(|name| match types.get(&name) {
                        Some(Ty::Array(elem)) => Some((name, (**elem).clone())),
                        _ => None,
                    })
                    .collect();
                arrays.sort_by(|a, b| a.0.cmp(&b.0));
                b.switch_to_block(body_block);
                let mut body_vars = vars.clone();
                let mut body_types = types.clone();
                loops.push(LoopCtx {
                    exit_cleanup,
                    next_block,
                });
                let body_term = emit_proc_stmts(
                    b,
                    cg,
                    body,
                    &mut body_vars,
                    &mut body_types,
                    loops,
                    ret_desc,
                )?;
                loops.pop();
                if !body_term {
                    b.ins().jump(next_block, &[]);
                }
                b.switch_to_block(next_block);
                let _ = cg.call_rt(b, cg.rt.loop_iter_begin, &[]);
                emit_copy_cycle(b, cg, vars, &carried, &arrays)?;
                let _ = cg.call_rt(b, cg.rt.loop_iter_commit, &[]);
                b.ins().jump(header, &[]);
                b.switch_to_block(exit_cleanup);
                let _ = cg.call_rt(b, cg.rt.loop_exit_begin, &[]);
                emit_copy_cycle(b, cg, vars, &carried, &arrays)?;
                let _ = cg.call_rt(b, cg.rt.loop_exit_commit, &[]);
                b.ins().jump(exit, &[]);
                b.switch_to_block(exit);
            }
            Stmt::Provide { .. } => {
                return Err("codegen: provide is only allowed inside test declarations".into());
            }
            Stmt::Block(body) => {
                let mut block_vars = vars.clone();
                let mut block_types = types.clone();
                let block_term = emit_proc_stmts(
                    b,
                    cg,
                    body,
                    &mut block_vars,
                    &mut block_types,
                    loops,
                    ret_desc,
                )?;
                if block_term {
                    terminated = true;
                }
            }
            Stmt::Break => {
                let ctx = loops.last().cloned().ok_or("codegen: break outside loop")?;
                b.ins().jump(ctx.exit_cleanup, &[]);
                terminated = true;
            }
            Stmt::Continue => {
                let ctx = loops
                    .last()
                    .cloned()
                    .ok_or("codegen: continue outside loop")?;
                b.ins().jump(ctx.next_block, &[]);
                terminated = true;
            }
            Stmt::Spawn {
                name,
                ty,
                proc,
                args,
                ..
            } => {
                let vals = snapshot(b, vars);
                let arg_vals = args
                    .iter()
                    .map(|a| cg.emit(b, a, &vals, types))
                    .collect::<R<Vec<_>>>()?;
                if arg_vals.len() > 8 {
                    return Err(format!("codegen: spawn of {proc} supports at most 8 arguments").into());
                }
                let (arg_types, out_ty) = cg
                    .layout
                    .proc_signatures
                    .get(proc)
                    .cloned()
                    .ok_or_else(|| format!("codegen: spawn target {proc} not found"))?;
                if arg_types.len() != arg_vals.len() {
                    return Err(format!("codegen: spawn arity mismatch for {proc}").into());
                }
                let thunk_id = *cg
                    .task_thunks
                    .and_then(|m| m.get(proc))
                    .ok_or_else(|| format!("codegen: missing task thunk for {proc}"))?;
                let fref = cg.module.declare_func_in_func(thunk_id, b.func);
                let addr = b.ins().func_addr(I64, fref);
                let nargs_val = b.ins().iconst(I64, arg_vals.len() as i64);
                let ret_desc = match &out_ty {
                    Some(t) => cg.layout.desc_id(t)? as i64,
                    None => u32::MAX as i64,
                };
                let ret_desc_val = b.ins().iconst(I64, ret_desc);
                let mut spawn_args = vec![addr, nargs_val, ret_desc_val];
                for i in 0..8 {
                    if i < arg_vals.len() {
                        let desc = cg.layout.desc_id(&arg_types[i])? as i64;
                        let desc_val = b.ins().iconst(I64, desc);
                        spawn_args.push(desc_val);
                        spawn_args.push(arg_vals[i]);
                    } else {
                        let zero = b.ins().iconst(I64, 0);
                        spawn_args.push(zero);
                        spawn_args.push(zero);
                    }
                }
                let task = cg.call_rt(b, cg.rt.spawn, &spawn_args);
                if let (Some(var), Some(var_ty)) = (name, ty) {
                    let v = b.declare_var(I64);
                    b.def_var(v, task);
                    vars.insert(var.clone(), v);
                    types.insert(var.clone(), var_ty.clone());
                }
            }
            Stmt::Call { proc, args, mode } => {
                let vals = snapshot(b, vars);
                let arg_vals = args
                    .iter()
                    .map(|a| cg.emit(b, a, &vals, types))
                    .collect::<R<Vec<_>>>()?;
                let ext_sig = cg.layout.extern_procs.get(proc).cloned();
                let result = if let Some((arg_types, out_ty)) = ext_sig {
                    if arg_vals.len() > 8 {
                        return Err(format!(
                            "codegen: extern proc {proc} supports at most 8 arguments"
                        )
                        .into());
                    }
                    let mut desc_ids = vec![];
                    for ty in &arg_types {
                        desc_ids.push(cg.type_desc(ty)? as i64);
                    }
                    let res_desc = match &out_ty {
                        Some(ty) => cg.type_desc(ty)? as i64,
                        None => 0,
                    };
                    let lit_id =
                        *cg.literals.get(proc).ok_or_else(|| {
                            format!("codegen: missing literal for extern proc {proc}")
                        })? as i64;
                    let lit_val = b.ins().iconst(I64, lit_id);
                    let op_val = cg.call_rt(b, cg.rt.text_literal, &[lit_val]);
                    let count_val = b.ins().iconst(I64, arg_vals.len() as i64);
                    let mut ext_args = vec![op_val, count_val];
                    for i in 0..8 {
                        if i < arg_vals.len() {
                            ext_args.push(b.ins().iconst(I64, desc_ids[i]));
                            ext_args.push(arg_vals[i]);
                        } else {
                            let zero = b.ins().iconst(I64, 0);
                            ext_args.push(zero);
                            ext_args.push(zero);
                        }
                    }
                    ext_args.push(b.ins().iconst(I64, res_desc));
                    cg.call_rt(b, cg.rt.ext_call, &ext_args)
                } else if let Some(kind) = async_builtin_kind(proc) {
                    let rt = cg.rt;
                    match kind {
                        "channel_new" => {
                            let elem_ty = match mode {
                                CallMode::Bind { ty, .. } => match ty {
                                    Ty::Channel(inner) => (**inner).clone(),
                                    _ => return Err("codegen: channel_new requires Channel<T>".into()),
                                },
                                CallMode::Assign { name } => match types.get(name) {
                                    Some(Ty::Channel(inner)) => (**inner).clone(),
                                    _ => return Err("codegen: channel_new requires Channel<T>".into()),
                                },
                                CallMode::Discard => {
                                    return Err("codegen: channel_new result must be bound".into());
                                }
                            };
                            let desc = cg.layout.desc_id(&elem_ty)? as i64;
                            let desc_val = b.ins().iconst(I64, desc);
                            cg.call_rt(b, rt.channel_new, &[desc_val])
                        }
                        "channel_send" => cg.call_rt(b, rt.channel_send, &[arg_vals[0], arg_vals[1]]),
                        "channel_recv" => cg.call_rt(b, rt.channel_recv, &[arg_vals[0]]),
                        "channel_try_recv" => cg.call_rt(b, rt.channel_try_recv, &[arg_vals[0]]),
                        "channel_close" => cg.call_rt(b, rt.channel_close, &[arg_vals[0]]),
                        "channel_is_closed" => cg.call_rt(b, rt.channel_is_closed, &[arg_vals[0]]),
                        "select_recv" => cg.call_rt(b, rt.select_recv, &[arg_vals[0], arg_vals[1]]),
                        "await" => cg.call_rt(b, rt.await_task, &[arg_vals[0]]),
                        "await_timeout" => cg.call_rt(b, rt.await_timeout, &[arg_vals[0], arg_vals[1]]),
                        "cancel" => cg.call_rt(b, rt.cancel_task, &[arg_vals[0]]),
                        "task_cancelled" => cg.call_rt(b, rt.task_cancelled, &[]),
                        _ => return Err(format!("codegen: unknown async builtin {proc}").into()),
                    }
                } else if let Some(proc_id) = crate::registry::builtin_proc_id(proc) {
                    let rt = cg.rt;
                    match proc_id {
                        crate::registry::BuiltinProc::ReadLine => {
                            let zero = b.ins().iconst(I64, 0);
                            cg.call_rt(b, rt.read_line, &[zero])
                        }
                        crate::registry::BuiltinProc::ReadFile => {
                            cg.call_rt(b, rt.read_file, &[arg_vals[0]])
                        }
                        crate::registry::BuiltinProc::Print => {
                            cg.call_rt(b, rt.print_text, &[arg_vals[0]])
                        }
                        crate::registry::BuiltinProc::Println => {
                            cg.call_rt(b, rt.println_text, &[arg_vals[0]])
                        }
                        crate::registry::BuiltinProc::PrintlnInt => {
                            cg.call_rt(b, rt.println_int, &[arg_vals[0]])
                        }
                        crate::registry::BuiltinProc::PrintlnBool => {
                            cg.call_rt(b, rt.println_bool, &[arg_vals[0]])
                        }
                        crate::registry::BuiltinProc::WriteFile => {
                            cg.call_rt(b, rt.write_file, &[arg_vals[0], arg_vals[1]])
                        }
                        crate::registry::BuiltinProc::NowMs => {
                            let zero = b.ins().iconst(I64, 0);
                            cg.call_rt(b, rt.now_ms, &[zero])
                        }
                        crate::registry::BuiltinProc::SleepMs => {
                            cg.call_rt(b, rt.sleep_ms, &[arg_vals[0]])
                        }
                        crate::registry::BuiltinProc::RandomBounded => {
                            cg.call_rt(b, rt.random_bounded, &[arg_vals[0]])
                        }
                        crate::registry::BuiltinProc::SchedulerNew => {
                            let zero = b.ins().iconst(I64, 0);
                            cg.call_rt(b, rt.scheduler_new, &[zero])
                        }
                        crate::registry::BuiltinProc::SchedulerSchedule => cg.call_rt(
                            b,
                            rt.scheduler_schedule,
                            &[arg_vals[0], arg_vals[1], arg_vals[2], arg_vals[3]],
                        ),
                        crate::registry::BuiltinProc::SchedulerCancel => {
                            cg.call_rt(b, rt.scheduler_cancel, &[arg_vals[0], arg_vals[1]])
                        }
                        crate::registry::BuiltinProc::SchedulerNextDue => {
                            cg.call_rt(b, rt.scheduler_next_due, &[arg_vals[0], arg_vals[1]])
                        }
                        crate::registry::BuiltinProc::SchedulerTake => {
                            cg.call_rt(b, rt.scheduler_take, &[arg_vals[0], arg_vals[1]])
                        }
                        crate::registry::BuiltinProc::NetworkRequest => {
                            cg.call_rt(b, rt.network_request, &[arg_vals[0]])
                        }
                        crate::registry::BuiltinProc::NetworkRetry => {
                            cg.call_rt(b, rt.network_retry, &[arg_vals[0], arg_vals[1]])
                        }
                        crate::registry::BuiltinProc::ChannelNew
                        | crate::registry::BuiltinProc::ChannelSend
                        | crate::registry::BuiltinProc::ChannelRecv
                        | crate::registry::BuiltinProc::ChannelTryRecv
                        | crate::registry::BuiltinProc::ChannelClose
                        | crate::registry::BuiltinProc::ChannelIsClosed
                        | crate::registry::BuiltinProc::SelectRecv
                        | crate::registry::BuiltinProc::Await
                        | crate::registry::BuiltinProc::AwaitTimeout
                        | crate::registry::BuiltinProc::Cancel
                        | crate::registry::BuiltinProc::TaskCancelled => {
                            return Err(format!("codegen: async builtin {proc} not dispatched").into());
                        }
                    }
                } else {
                    let id = *cg
                        .func_ids
                        .get(proc)
                        .ok_or_else(|| format!("codegen: unknown procedure {proc}"))?;
                    cg.call_func(b, id, &arg_vals)
                };
                match mode {
                    CallMode::Discard => {}
                    CallMode::Bind { name, ty, .. } => {
                        let var = b.declare_var(I64);
                        b.def_var(var, result);
                        vars.insert(name.clone(), var);
                        types.insert(name.clone(), crate::imp::erase_view(ty));
                    }
                    CallMode::Assign { name } => {
                        let var = *vars
                            .get(name)
                            .ok_or_else(|| format!("codegen: unknown variable {name}"))?;
                        b.def_var(var, result);
                    }
                }
                let is_builtin_id = crate::registry::builtin_proc_id(proc);
                let blocking_builtin = async_builtin_kind(proc).is_some_and(|k| k != "task_cancelled")
                    || is_builtin_id == Some(crate::registry::BuiltinProc::SleepMs);
                let needs_check = cg.layout.has_concurrency
                    && (!cg.layout.extern_procs.contains_key(proc) && is_builtin_id.is_none()
                        || blocking_builtin);
                if needs_check {
                    let cancelled = cg.call_rt(b, cg.rt.task_cancelled, &[]);
                    let cond = truthy(b, cancelled);
                    let cancel_block = b.create_block();
                    let cont_block = b.create_block();
                    b.ins().brif(cond, cancel_block, &[], cont_block, &[]);
                    b.switch_to_block(cancel_block);
                    let _ = cg.call_rt(b, cg.rt.task_scope_exit, &[]);
                    let zero = b.ins().iconst(I64, 0);
                    b.ins().return_(&[zero]);
                    b.switch_to_block(cont_block);
                }
            }
        }
    }
    Ok(terminated)
}

#[allow(clippy::too_many_arguments)]
fn define_proc_function(
    module: &mut ObjectModule,
    rt: &Runtime,
    func_ids: &Map<String, FuncId>,
    func_types: &Map<String, Ty>,
    literals: &Map<String, usize>,
    layout: &Layout,
    proofs: &ProofSet,
    mode: ElisionMode,
    stats: &RefCell<ElisionStats>,
    task_thunks: &Map<String, FuncId>,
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
            types.insert(name.clone(), crate::imp::erase_view(ty));
        }
        let ret_desc = p.out.as_ref().map(|ty| layout.desc_id(ty)).transpose()?;
        let terminated = {
            let mut cg = Cg {
                module,
                rt,
                func_ids,
                func_types,
                literals,
                layout,
                proofs,
                mode,
                stats,
                symbol: &p.name,
                task_thunks: Some(task_thunks),
            };
            if cg.layout.has_concurrency {
                let _ = cg.call_rt(&mut b, cg.rt.task_scope_enter, &[]);
                let cancelled = cg.call_rt(&mut b, cg.rt.task_cancelled, &[]);
                let cond = truthy(&mut b, cancelled);
                let cancel_block = b.create_block();
                let cont_block = b.create_block();
                b.ins().brif(cond, cancel_block, &[], cont_block, &[]);
                b.switch_to_block(cancel_block);
                let _ = cg.call_rt(&mut b, cg.rt.task_scope_exit, &[]);
                let zero = b.ins().iconst(I64, 0);
                b.ins().return_(&[zero]);
                b.switch_to_block(cont_block);
            }
            let mut loops: Vec<LoopCtx> = vec![];
            let term = emit_proc_stmts(
                &mut b, &mut cg, &p.body, &mut vars, &mut types, &mut loops, ret_desc,
            )?;
            if !term && cg.layout.has_concurrency {
                let _ = cg.call_rt(&mut b, cg.rt.task_scope_exit, &[]);
            }
            term
        };
        if !terminated {
            let zero = b.ins().iconst(I64, 0);
            b.ins().return_(&[zero]);
        }
        let cfg = cg_target_config(module);
        b.seal_all_blocks();
        b.finalize(cfg);
    }
    dump_clif(&ctx, &p.name);
    module
        .define_function(id, &mut ctx)
        .map_err(|e| format!("codegen: {e}"))?;
    Ok(())
}

fn define_proc_thunk(
    module: &mut ObjectModule,
    func_ids: &Map<String, FuncId>,
    p: &Proc,
    id: FuncId,
) -> R<()> {
    let mut sig = module.make_signature();
    sig.params.push(AbiParam::new(I64));
    sig.returns.push(AbiParam::new(I64));
    let mut ctx = Context::new();
    ctx.func = Function::with_name_signature(UserFuncName::user(0, id.as_u32()), sig);
    let mem = MemFlagsData::trusted();
    let mut fbc = FunctionBuilderContext::new();
    {
        let mut b = FunctionBuilder::new(&mut ctx.func, &mut fbc);
        let entry = b.create_block();
        b.append_block_params_for_function_params(entry);
        b.switch_to_block(entry);
        let ptr = b.block_params(entry)[0];
        let mut args = Vec::with_capacity(p.args.len());
        for i in 0..p.args.len() {
            args.push(b.ins().load(I64, mem, ptr, (i * 8) as i32));
        }
        let fref = module.declare_func_in_func(func_ids[&p.name], b.func);
        let call = b.ins().call(fref, &args);
        let result = b.inst_results(call)[0];
        b.ins().return_(&[result]);
        let cfg = cg_target_config(module);
        b.seal_all_blocks();
        b.finalize(cfg);
    }
    dump_clif(&ctx, &format!("__task_thunk_{}", p.name));
    module
        .define_function(id, &mut ctx)
        .map_err(|e| format!("codegen: {e}").into())
}

fn param_kind(ty: &Ty) -> u8 {
    match ty {
        Ty::View(inner) => param_kind(inner),
        Ty::Bool => 1,
        Ty::Int(..) => 0,
        Ty::Text => 4,
        Ty::Bytes => 5,
        Ty::Array(elem) if elem.boolean() => 3,
        Ty::Array(_) => 2,
        Ty::Record(_)
        | Ty::Enum(_)
        | Ty::Option(_)
        | Ty::Result(..)
        | Ty::Slice(_)
        | Ty::List(_)
        | Ty::Map(..)
        | Ty::Set(_) => 0,
        | Ty::Task(_)
        | Ty::Channel(_) => 0,
    }
}

fn result_kind(ty: Option<&Ty>) -> u8 {
    match ty {
        None => 2,
        Some(Ty::View(inner)) => result_kind(Some(inner)),
        Some(Ty::Bool) => 1,
        Some(Ty::Int(..)) => 0,
        Some(Ty::Text) => 4,
        Some(Ty::Bytes) => 5,
        Some(
            Ty::Array(_)
            | Ty::Record(_)
            | Ty::Enum(_)
            | Ty::Option(_)
            | Ty::Result(..)
            | Ty::Slice(_)
            | Ty::List(_)
            | Ty::Map(..)
            | Ty::Set(_)
            | Ty::Task(_)
            | Ty::Channel(_),
        ) => 2,
    }
}

#[allow(clippy::too_many_arguments)]
fn define_proc_entry(
    module: &mut ObjectModule,
    rt: &Runtime,
    func_ids: &Map<String, FuncId>,
    func_types: &Map<String, Ty>,
    literals: &Map<String, usize>,
    layout: &Layout,
    proofs: &ProofSet,
    mode: ElisionMode,
    stats: &RefCell<ElisionStats>,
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
            types.insert(name.clone(), crate::imp::erase_view(ty));
        }
        let mut domain_ok = b.ins().iconst(I64, 1);
        {
            let mut cg = Cg {
                module,
                rt,
                func_ids,
                func_types,
                literals,
                layout,
                proofs,
                mode,
                stats,
                symbol: &p.name,
                task_thunks: None,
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
    dump_clif(&ctx, &format!("__entry_proc_{}", p.name));
    module
        .define_function(entry_id, &mut ctx)
        .map_err(|e| format!("codegen: {e}"))?;
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn define_service_entry(
    module: &mut ObjectModule,
    rt: &Runtime,
    func_ids: &Map<String, FuncId>,
    func_types: &Map<String, Ty>,
    literals: &Map<String, usize>,
    layout: &Layout,
    proofs: &ProofSet,
    mode: ElisionMode,
    stats: &RefCell<ElisionStats>,
    handler: EntryTarget<'_>,
    target_id: FuncId,
    wrapper_id: FuncId,
) -> R<()> {
    let mut sig = module.make_signature();
    sig.params.push(AbiParam::new(I64));
    sig.params.push(AbiParam::new(I64));
    sig.params.push(AbiParam::new(I64));
    sig.returns.push(AbiParam::new(I64));
    let mut ctx = Context::new();
    ctx.func = Function::with_name_signature(UserFuncName::user(0, wrapper_id.as_u32()), sig);
    let mem = MemFlagsData::trusted();
    let mut fbc = FunctionBuilderContext::new();
    {
        let mut b = FunctionBuilder::new(&mut ctx.func, &mut fbc);
        let entry = b.create_block();
        b.append_block_params_for_function_params(entry);
        b.switch_to_block(entry);
        let params = b.block_params(entry).to_vec();
        let args = handler.args();
        let mut vals = Map::new();
        let mut types = Map::new();
        for (i, (name, ty)) in args.iter().enumerate() {
            vals.insert(name.clone(), params[i]);
            types.insert(name.clone(), crate::imp::erase_view(ty));
        }
        let out_ptr = params[2];
        let mut domain_ok = b.ins().iconst(I64, 1);
        {
            let mut cg = Cg {
                module,
                rt,
                func_ids,
                func_types,
                literals,
                layout,
                proofs,
                mode,
                stats,
                symbol: handler.name(),
                task_thunks: None,
            };
            for (name, ty) in args {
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
            let pre = cg.emit(&mut b, handler.pre(), &vals, &types)?;
            let pre_cond = truthy(&mut b, pre);
            let pre_fail = b.create_block();
            let call_block = b.create_block();
            b.ins().brif(pre_cond, call_block, &[], pre_fail, &[]);
            b.switch_to_block(pre_fail);
            let three = b.ins().iconst(I64, 3);
            b.ins().return_(&[three]);
            b.switch_to_block(call_block);
            let call_args: Vec<Value> = args.iter().map(|(name, _)| vals[name]).collect();
            let fref = module.declare_func_in_func(target_id, b.func);
            let call = b.ins().call(fref, &call_args);
            let result = b.inst_results(call)[0];
            b.ins().store(mem, result, out_ptr, 0);
            let zero = b.ins().iconst(I64, 0);
            b.ins().return_(&[zero]);
        }
        let cfg = cg_target_config(module);
        b.seal_all_blocks();
        b.finalize(cfg);
    }
    dump_clif(&ctx, &format!("__service_{}", handler.name()));
    module
        .define_function(wrapper_id, &mut ctx)
        .map_err(|e| format!("codegen: {e}"))?;
    Ok(())
}

struct EntryMeta {
    param_kinds: Vec<u8>,
    param_bounds: Vec<(String, String)>,
    result_kind: u8,
    text_literals: Vec<String>,
    desc_source: String,
    service: Option<ServiceMeta>,
}

fn collect_text_literals_expr(x: &E, out: &mut Vec<String>) {
    if x.0 == "text_lit"
        && let Some(content) = x.1.first()
        && !out.contains(&content.0)
    {
        out.push(content.0.clone());
    }
    for child in &x.1 {
        collect_text_literals_expr(child, out);
    }
}

fn collect_text_literals_stmts(stmts: &[Stmt], out: &mut Vec<String>) {
    for stmt in stmts {
        match stmt {
            Stmt::Let { init, .. } => collect_text_literals_expr(init, out),
            Stmt::Assign { value, .. } => collect_text_literals_expr(value, out),
            Stmt::IndexAssign { index, value, .. } => {
                collect_text_literals_expr(index, out);
                collect_text_literals_expr(value, out);
            }
            Stmt::If {
                cond,
                then_body,
                else_body,
            } => {
                collect_text_literals_expr(cond, out);
                collect_text_literals_stmts(then_body, out);
                collect_text_literals_stmts(else_body, out);
            }
            Stmt::While {
                cond,
                invariants,
                decreases,
                body,
            } => {
                collect_text_literals_expr(cond, out);
                for inv in invariants {
                    collect_text_literals_expr(inv, out);
                }
                for d in decreases {
                    collect_text_literals_expr(d, out);
                }
                collect_text_literals_stmts(body, out);
            }
            Stmt::Assert(cond, _, _) => collect_text_literals_expr(cond, out),
            Stmt::Return(Some(value)) => collect_text_literals_expr(value, out),
            Stmt::Call { args, .. } => {
                for arg in args {
                    collect_text_literals_expr(arg, out);
                }
            }
            Stmt::Spawn { args, .. } => {
                for arg in args {
                    collect_text_literals_expr(arg, out);
                }
            }
            Stmt::Block(body) => collect_text_literals_stmts(body, out),
            _ => {}
        }
    }
}

fn collect_module_literals(module: &Module) -> Vec<String> {
    let mut out = vec![];
    for rec in &module.records {
        for inv in &rec.invariants {
            collect_text_literals_expr(inv, &mut out);
        }
    }
    for f in &module.funs {
        collect_text_literals_expr(&f.p, &mut out);
        collect_text_literals_expr(&f.q, &mut out);
        if let Some(dec) = &f.decreases {
            collect_text_literals_expr(dec, &mut out);
        }
        if let Some(body) = &f.body {
            collect_text_literals_expr(body, &mut out);
        }
    }
    for p in &module.procs {
        if p.external && !out.contains(&p.name) {
            out.push(p.name.clone());
        }
        collect_text_literals_expr(&p.p, &mut out);
        collect_text_literals_expr(&p.q, &mut out);
        if let Some(dec) = &p.decreases {
            collect_text_literals_expr(dec, &mut out);
        }
        collect_text_literals_stmts(&p.body, &mut out);
    }
    out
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
    fn pre(&self) -> &E {
        match self {
            Self::Fun(f) => &f.p,
            Self::Proc(p) => &p.p,
        }
    }
}

struct ServiceMeta {
    name: String,
    handler: String,
    key_desc: u32,
    state_desc: u32,
    event_desc: u32,
    transition_desc: u32,
    effects_desc: u32,
    effect_desc: u32,
    state_field: usize,
    effects_field: usize,
}

fn service_meta(module: &Module, service: &ServiceDecl, layout: &Layout) -> R<ServiceMeta> {
    let handler = if let Some(f) = module.funs.iter().find(|f| f.name == service.handler) {
        EntryTarget::Fun(f)
    } else if let Some(p) = module.procs.iter().find(|p| p.name == service.handler) {
        EntryTarget::Proc(p)
    } else {
        return Err(format!("codegen: unknown service handler {}", service.handler).into());
    };
    let args = handler.args();
    if args.len() != 2 {
        return Err(format!(
            "codegen: service handler {} must take 2 args",
            service.handler
        )
        .into());
    }
    let out = handler.out().ok_or_else(|| {
        format!(
            "codegen: service handler {} must return Transition",
            service.handler
        )
    })?;
    let Ty::Record(transition_name) = out else {
        return Err("codegen: service handler must return Transition record".into());
    };
    let transition = find_record_decl(module, transition_name)
        .ok_or_else(|| format!("codegen: unknown transition record {transition_name}"))?;
    let state_ty = &args[0].1;
    let event_ty = &args[1].1;
    let state_field = transition
        .fields
        .iter()
        .position(|(name, _)| name == "state")
        .ok_or("codegen: transition record must have field state")?;
    let effects_field = transition
        .fields
        .iter()
        .position(|(name, _)| name == "effects")
        .ok_or("codegen: transition record must have field effects")?;
    let Ty::List(effect_ty) = &transition.fields[effects_field].1 else {
        return Err("codegen: transition.effects must be List<Effect>".into());
    };
    Ok(ServiceMeta {
        name: service.name.clone(),
        handler: service.handler.clone(),
        key_desc: layout.desc_id(&service.key)?,
        state_desc: layout.desc_id(state_ty)?,
        event_desc: layout.desc_id(event_ty)?,
        transition_desc: layout.desc_id(out)?,
        effects_desc: layout.desc_id(&transition.fields[effects_field].1)?,
        effect_desc: layout.desc_id(effect_ty)?,
        state_field,
        effects_field,
    })
}

fn emit_object(
    module_src: &Module,
    entry: Option<EntryTarget<'_>>,
    service: Option<&ServiceDecl>,
    proofs: &ProofSet,
    mode: ElisionMode,
) -> R<(Vec<u8>, EntryMeta, ElisionStats)> {
    let stats = RefCell::new(ElisionStats::new(mode, proofs.digest()));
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
    let text_literals = collect_module_literals(module_src);
    let literals: Map<String, usize> = text_literals
        .iter()
        .enumerate()
        .map(|(i, s)| (s.clone(), i))
        .collect();
    let mut func_ids = Map::new();
    let mut func_types = Map::new();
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
        func_types.insert(f.name.clone(), crate::imp::erase_view(&f.out));
    }
    for (i, p) in module_src.procs.iter().enumerate() {
        if p.external {
            continue;
        }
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
    let mut task_thunks: Map<String, FuncId> = Map::new();
    for (i, p) in module_src.procs.iter().enumerate() {
        if p.external || p.args.len() > 8 {
            continue;
        }
        let mut sig = module.make_signature();
        sig.params.push(AbiParam::new(I64));
        sig.returns.push(AbiParam::new(I64));
        let tname = format!("axiom_task_thunk_{i}_{}", p.name);
        let tid = module
            .declare_function(&tname, Linkage::Local, &sig)
            .map_err(|e| format!("codegen: {e}"))?;
        task_thunks.insert(p.name.clone(), tid);
    }
    let layout = build_layout(module_src)?;
    let mut entry_sig = module.make_signature();
    entry_sig.params.push(AbiParam::new(I64));
    entry_sig.params.push(AbiParam::new(I64));
    entry_sig.returns.push(AbiParam::new(I64));
    let entry_id = if entry.is_some() {
        Some(
            module
                .declare_function("axiom_entry", Linkage::Export, &entry_sig)
                .map_err(|e| format!("codegen: {e}"))?,
        )
    } else {
        None
    };
    let mut service_sig = module.make_signature();
    service_sig.params.push(AbiParam::new(I64));
    service_sig.params.push(AbiParam::new(I64));
    service_sig.params.push(AbiParam::new(I64));
    service_sig.returns.push(AbiParam::new(I64));
    let service_id = if service.is_some() {
        Some(
            module
                .declare_function("axiom_service_handle", Linkage::Export, &service_sig)
                .map_err(|e| format!("codegen: {e}"))?,
        )
    } else {
        None
    };
    let service_info = match service {
        Some(service) => Some(service_meta(module_src, service, &layout)?),
        None => None,
    };
    for f in &module_src.funs {
        define_function(
            &mut module,
            &rt,
            &func_ids,
            &func_types,
            &literals,
            &layout,
            proofs,
            mode,
            &stats,
            f,
            func_ids[&f.name],
        )?;
    }
    for p in &module_src.procs {
        if p.external {
            continue;
        }
        define_proc_function(
            &mut module,
            &rt,
            &func_ids,
            &func_types,
            &literals,
            &layout,
            proofs,
            mode,
            &stats,
            &task_thunks,
            p,
            func_ids[&p.name],
        )?;
    }
    for p in &module_src.procs {
        if let Some(&tid) = task_thunks.get(&p.name) {
            define_proc_thunk(&mut module, &func_ids, p, tid)?;
        }
    }
    if let Some(entry) = entry {
        let entry_id = entry_id.expect("entry id");
        match entry {
            EntryTarget::Fun(f) => define_entry(
                &mut module,
                &rt,
                &func_ids,
                &func_types,
                &literals,
                &layout,
                proofs,
                mode,
                &stats,
                f,
                func_ids[&f.name],
                entry_id,
            )?,
            EntryTarget::Proc(p) => define_proc_entry(
                &mut module,
                &rt,
                &func_ids,
                &func_types,
                &literals,
                &layout,
                proofs,
                mode,
                &stats,
                p,
                func_ids[&p.name],
                entry_id,
            )?,
        }
    }
    if let (Some(service), Some(service_id)) = (service, service_id) {
        let handler = if let Some(f) = module_src.funs.iter().find(|f| f.name == service.handler) {
            EntryTarget::Fun(f)
        } else {
            let p = module_src
                .procs
                .iter()
                .find(|p| p.name == service.handler)
                .ok_or_else(|| format!("codegen: unknown service handler {}", service.handler))?;
            EntryTarget::Proc(p)
        };
        define_service_entry(
            &mut module,
            &rt,
            &func_ids,
            &func_types,
            &literals,
            &layout,
            proofs,
            mode,
            &stats,
            handler,
            func_ids[&service.handler],
            service_id,
        )?;
    }
    let meta = EntryMeta {
        param_kinds: entry
            .map(|e| e.args().iter().map(|(_, ty)| param_kind(ty)).collect())
            .unwrap_or_default(),
        param_bounds: entry
            .map(|e| {
                e.args()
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
                    .collect()
            })
            .unwrap_or_default(),
        result_kind: entry.map(|e| result_kind(e.out())).unwrap_or(2),
        text_literals,
        desc_source: layout.desc_source(),
        service: service_info,
    };
    let product = module.finish();
    let bytes = product
        .emit()
        .map_err(|e| format!("codegen: object emission failed: {e}"))?;
    Ok((bytes, meta, stats.into_inner()))
}

static BUILD_COUNTER: AtomicU64 = AtomicU64::new(0);

pub(super) fn compile(
    module: &Module,
    out: &str,
    proofs: &ProofSet,
    mode: ElisionMode,
) -> R<(String, ElisionStats)> {
    let service = match module.services.as_slice() {
        [] => None,
        [service] => Some(service),
        _ => return Err("multiple service declarations".into()),
    };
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
    let entry = if service.is_some() {
        if !entries.is_empty() {
            return Err("service module cannot also declare entry fn/proc".into());
        }
        None
    } else {
        match entries.as_slice() {
            [entry] => Some(*entry),
            [] => {
                return Err("module has no entry function; mark one with entry fn".into());
            }
            _ => return Err("multiple entry functions".into()),
        }
    };
    let entry_name = match (service, entry) {
        (Some(service), _) => format!("service {}", service.name),
        (None, Some(entry)) => entry.name().to_string(),
        _ => unreachable!(),
    };
    let (object, meta, stats) = emit_object(module, entry, service, proofs, mode)?;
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
        let literals = meta
            .text_literals
            .iter()
            .map(|s| format!("{s:?}"))
            .collect::<Vec<_>>()
            .join(", ");
        let source = if let Some(service) = &meta.service {
            format!(
                "const SERVICE_NAME: &str = {:?};\nconst SERVICE_HANDLER: &str = {:?};\nconst KEY_DESC: u32 = {};\nconst STATE_DESC: u32 = {};\nconst EVENT_DESC: u32 = {};\nconst TRANSITION_DESC: u32 = {};\nconst EFFECTS_DESC: u32 = {};\nconst EFFECT_DESC: u32 = {};\nconst STATE_FIELD: usize = {};\nconst EFFECTS_FIELD: usize = {};\nconst TEXT_LITERALS: &[&str] = &[{literals}];\n{}\n{}\n{}\n{}\n{}\n{}",
                service.name,
                service.handler,
                service.key_desc,
                service.state_desc,
                service.event_desc,
                service.transition_desc,
                service.effects_desc,
                service.effect_desc,
                service.state_field,
                service.effects_field,
                meta.desc_source,
                format!(
                    "#[allow(dead_code)]\nmod netclient {{\n{}\n}}\n#[allow(dead_code)]\npub mod protocol_codec {{\n{}\n}}\n",
                    include_str!("network_client.rs"),
                    include_str!("protocol.rs")
                ),
                include_str!("runtime_main.rs"),
                include_str!("service_pg.rs"),
                include_str!("service_kafka.rs"),
                include_str!("service_runtime.rs")
            )
        } else {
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
            format!(
                "const PARAM_KINDS: &[u8] = &[{kinds}];\nconst PARAM_BOUNDS: &[(&str, &str)] = &[{bounds}];\nconst RESULT_KIND: u8 = {};\nconst TEXT_LITERALS: &[&str] = &[{literals}];\n{}\n{}\n{}",
                meta.result_kind,
                meta.desc_source,
                format!(
                    "#[allow(dead_code)]\nmod netclient {{\n{}\n}}\n#[allow(dead_code)]\npub mod protocol_codec {{\n{}\n}}\n",
                    include_str!("network_client.rs"),
                    include_str!("protocol.rs")
                ),
                include_str!("runtime_main.rs")
            )
        };
        std::fs::write(&source_path, source)
            .map_err(|e| format!("cannot write runtime wrapper: {e}"))?;
        let rustc = std::env::var("RUSTC").unwrap_or_else(|_| "rustc".into());
        let mut link = Command::new(&rustc);
        link.arg("--edition=2024")
            .arg("--crate-name")
            .arg("axiom_program")
            .arg("--remap-path-prefix")
            .arg(format!("{}=axiom-build", dir.display()))
            .arg("-C")
            .arg("opt-level=2")
            .arg("-C")
            .arg("debuginfo=0");
        if meta.service.is_some() {
            link.arg("--cfg").arg("axiom_service");
        }
        link.arg(&source_path)
            .arg("-o")
            .arg(out)
            .arg("-C")
            .arg(format!("link-arg={}", object_path.display()));
        if cfg!(target_os = "windows") {
            // Reproducible PE: deterministic timestamp and debug directory data,
            // so cache hits and misses produce byte-identical executables.
            link.arg("-C").arg("link-arg=/Brepro");
            link.arg("-C").arg("link-arg=/DEBUG:NONE");
        }
        if cfg!(target_os = "linux") {
            // Cranelift emits absolute relocations for runtime symbols; link a
            // non-PIE executable on ELF targets instead of the default PIE.
            link.arg("-C").arg("relocation-model=static");
        }
        let output = link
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
    Ok((entry_name, stats))
}
