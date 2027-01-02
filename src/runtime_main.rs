// Runtime linked into native Axiom programs. Compiled together with a small
// generated wrapper by rustc; native functions are emitted separately by
// Cranelift and linked from an object file.
use std::cell::{Cell, RefCell};
use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::io::{BufRead, Write};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

const BASE: u64 = 1_000_000_000;
const MAX_LIMBS: usize = 2192;
const SMALL_MIN: i64 = -(1 << 62);
const SMALL_MAX: i64 = (1 << 62) - 1;

static GLOBAL_ARENA_LIVE: std::sync::atomic::AtomicI64 = std::sync::atomic::AtomicI64::new(0);
static GLOBAL_ARENA_PEAK: std::sync::atomic::AtomicI64 = std::sync::atomic::AtomicI64::new(0);

fn global_arena_delta(delta: i64) {
    use std::sync::atomic::Ordering as AtomicOrd;
    if delta == 0 {
        return;
    }
    let now = GLOBAL_ARENA_LIVE.fetch_add(delta, AtomicOrd::SeqCst) + delta;
    if delta > 0 {
        let mut peak = GLOBAL_ARENA_PEAK.load(AtomicOrd::SeqCst);
        while now > peak {
            match GLOBAL_ARENA_PEAK.compare_exchange_weak(
                peak,
                now,
                AtomicOrd::SeqCst,
                AtomicOrd::SeqCst,
            ) {
                Ok(_) => break,
                Err(observed) => peak = observed,
            }
        }
    }
}

struct RawAlloc {
    ptr: *mut u64,
    words: usize,
}
struct ArrayAlloc {
    header: *mut AxiomArray,
    data: *mut u64,
    len: usize,
}
#[derive(Default)]
struct Arena {
    bigs: Vec<*mut Big>,
    texts: Vec<*mut String>,
    bytes: Vec<*mut Vec<u8>>,
    arrays: Vec<ArrayAlloc>,
    raws: Vec<RawAlloc>,
}
impl Arena {
    fn clear(&mut self) {
        let removed = self.live() as i64;
        for ptr in self.bigs.drain(..) {
            unsafe {
                drop(Box::from_raw(ptr));
            }
        }
        for ptr in self.texts.drain(..) {
            unsafe {
                drop(Box::from_raw(ptr));
            }
        }
        for ptr in self.bytes.drain(..) {
            unsafe {
                drop(Box::from_raw(ptr));
            }
        }
        for alloc in self.arrays.drain(..) {
            unsafe {
                drop(Box::from_raw(alloc.header));
                drop(Box::from_raw(std::ptr::slice_from_raw_parts_mut(
                    alloc.data, alloc.len,
                )));
            }
        }
        for alloc in self.raws.drain(..) {
            unsafe {
                drop(Box::from_raw(std::ptr::slice_from_raw_parts_mut(
                    alloc.ptr,
                    alloc.words,
                )));
            }
        }
        if removed > 0 {
            global_arena_delta(-removed);
        }
    }
    fn live(&self) -> usize {
        self.bigs.len()
            + self.texts.len()
            + self.bytes.len()
            + self.arrays.len()
            + self.raws.len()
    }
}
impl Drop for Arena {
    fn drop(&mut self) {
        self.clear();
    }
}
#[derive(Clone, Copy)]
struct LoopFrame {
    a: usize,
    b: usize,
    active: usize,
    parent: usize,
}
struct ArenaManager {
    arenas: Vec<Arena>,
    frames: Vec<LoopFrame>,
    override_target: Option<usize>,
    peak_live: usize,
    allocations: u64,
    resets: u64,
}
impl ArenaManager {
    fn new() -> Self {
        Self {
            arenas: vec![Arena::default()],
            frames: vec![],
            override_target: None,
            peak_live: 0,
            allocations: 0,
            resets: 0,
        }
    }
    fn target(&self) -> usize {
        self.override_target
            .unwrap_or_else(|| self.frames.last().map_or(0, |f| f.active))
    }
    fn note_alloc(&mut self) {
        self.allocations += 1;
        let live: usize = self.arenas.iter().map(Arena::live).sum();
        if live > self.peak_live {
            self.peak_live = live;
        }
    }
    fn clear_arena(&mut self, id: usize) {
        self.arenas[id].clear();
        self.resets += 1;
    }
}
thread_local! {
    static ARENA: RefCell<ArenaManager> = RefCell::new(ArenaManager::new());
}
fn with_arena<T>(f: impl FnOnce(&mut ArenaManager) -> T) -> T {
    ARENA.with(|cell| f(&mut cell.borrow_mut()))
}
fn alloc_big_box(value: Big) -> u64 {
    let ptr = Box::into_raw(Box::new(value));
    with_arena(|m| {
        let id = m.target();
        m.arenas[id].bigs.push(ptr);
        m.note_alloc();
    });
    global_arena_delta(1);
    ptr as u64
}
fn alloc_text_box(value: String) -> u64 {
    if value.len() as u128 > SMALL_MAX as u128 {
        fault("text length is too large");
    }
    let ptr = Box::into_raw(Box::new(value));
    with_arena(|m| {
        let id = m.target();
        m.arenas[id].texts.push(ptr);
        m.note_alloc();
    });
    global_arena_delta(1);
    ptr as u64
}
fn alloc_bytes_box(value: Vec<u8>) -> u64 {
    let ptr = Box::into_raw(Box::new(value));
    with_arena(|m| {
        let id = m.target();
        m.arenas[id].bytes.push(ptr);
        m.note_alloc();
    });
    global_arena_delta(1);
    ptr as u64
}
fn alloc_raw_words(words: usize) -> *mut u64 {
    let boxed = vec![0u64; words].into_boxed_slice();
    let ptr = Box::into_raw(boxed) as *mut u64;
    with_arena(|m| {
        let id = m.target();
        m.arenas[id].raws.push(RawAlloc { ptr, words });
        m.note_alloc();
    });
    global_arena_delta(1);
    ptr
}
fn alloc_array_values(values: Vec<u64>) -> u64 {
    let len = values.len();
    if len as u128 > SMALL_MAX as u128 {
        fault("array length is too large");
    }
    let boxed = values.into_boxed_slice();
    let data = Box::into_raw(boxed) as *mut u64;
    let header = Box::into_raw(Box::new(AxiomArray {
        len: len as u64,
        data,
    }));
    with_arena(|m| {
        let id = m.target();
        m.arenas[id].arrays.push(ArrayAlloc { header, data, len });
        m.note_alloc();
    });
    global_arena_delta(1);
    header as u64
}

fn fault(message: &str) -> ! {
    eprintln!("runtime error: {message}");
    std::process::exit(4)
}

#[derive(Clone)]
struct Big {
    neg: bool,
    limbs: Vec<u32>,
}

impl Big {
    fn zero() -> Self {
        Self {
            neg: false,
            limbs: vec![],
        }
    }
    fn normalize(&mut self) {
        while self.limbs.last() == Some(&0) {
            self.limbs.pop();
        }
        if self.limbs.is_empty() {
            self.neg = false;
        }
    }
    fn check_limit(&self) {
        if self.limbs.len() > MAX_LIMBS {
            fault("integer limit exceeded");
        }
    }
    fn from_i128(n: i128) -> Self {
        let neg = n < 0;
        let mut value = n.unsigned_abs();
        let mut limbs = vec![];
        while value > 0 {
            limbs.push((value % BASE as u128) as u32);
            value /= BASE as u128;
        }
        Self { neg, limbs }
    }
    fn to_small(&self) -> Option<i64> {
        if self.limbs.len() > 3 {
            return None;
        }
        let mut value: i128 = 0;
        for limb in self.limbs.iter().rev() {
            value = value * BASE as i128 + *limb as i128;
        }
        if self.neg {
            value = -value;
        }
        if (SMALL_MIN as i128..=SMALL_MAX as i128).contains(&value) {
            Some(value as i64)
        } else {
            None
        }
    }
    fn cmp_abs(&self, other: &Self) -> Ordering {
        self.limbs
            .len()
            .cmp(&other.limbs.len())
            .then_with(|| self.limbs.iter().rev().cmp(other.limbs.iter().rev()))
    }
    fn cmp(&self, other: &Self) -> Ordering {
        match (self.neg, other.neg) {
            (true, false) => Ordering::Less,
            (false, true) => Ordering::Greater,
            _ => self.cmp_abs(other).map_ordering(self.neg),
        }
    }
    fn add_abs(a: &[u32], b: &[u32]) -> Vec<u32> {
        let n = a.len().max(b.len());
        let mut out = Vec::with_capacity(n + 1);
        let mut carry = 0u64;
        for i in 0..n {
            let x = *a.get(i).unwrap_or(&0) as u64;
            let y = *b.get(i).unwrap_or(&0) as u64;
            let sum = x + y + carry;
            out.push((sum % BASE) as u32);
            carry = sum / BASE;
        }
        if carry > 0 {
            out.push(carry as u32);
        }
        out
    }
    fn sub_abs(a: &[u32], b: &[u32]) -> Vec<u32> {
        let mut out = Vec::with_capacity(a.len());
        let mut borrow = 0i64;
        for i in 0..a.len() {
            let x = a[i] as i64 - borrow;
            let y = *b.get(i).unwrap_or(&0) as i64;
            if x >= y {
                out.push((x - y) as u32);
                borrow = 0;
            } else {
                out.push((x + BASE as i64 - y) as u32);
                borrow = 1;
            }
        }
        while out.last() == Some(&0) {
            out.pop();
        }
        out
    }
    fn mul_abs(a: &[u32], b: &[u32]) -> Vec<u32> {
        if a.is_empty() || b.is_empty() {
            return vec![];
        }
        let mut out = vec![0u32; a.len() + b.len() + 1];
        for (i, x) in a.iter().enumerate() {
            let mut carry = 0u64;
            for (j, y) in b.iter().enumerate() {
                let cur = out[i + j] as u64 + *x as u64 * *y as u64 + carry;
                out[i + j] = (cur % BASE) as u32;
                carry = cur / BASE;
            }
            let mut k = i + b.len();
            while carry > 0 {
                let cur = out[k] as u64 + carry;
                out[k] = (cur % BASE) as u32;
                carry = cur / BASE;
                k += 1;
            }
        }
        while out.last() == Some(&0) {
            out.pop();
        }
        out
    }
    fn mul_small_abs(a: &[u32], k: u32) -> Vec<u32> {
        if k == 0 || a.is_empty() {
            return vec![];
        }
        let mut out = Vec::with_capacity(a.len() + 1);
        let mut carry = 0u64;
        for x in a {
            let cur = *x as u64 * k as u64 + carry;
            out.push((cur % BASE) as u32);
            carry = cur / BASE;
        }
        while carry > 0 {
            out.push((carry % BASE) as u32);
            carry /= BASE;
        }
        while out.last() == Some(&0) {
            out.pop();
        }
        out
    }
    fn div_rem_abs(a: &[u32], b: &[u32]) -> (Vec<u32>, Vec<u32>) {
        if b.is_empty() {
            fault("division by zero");
        }
        let mut q = vec![0u32; a.len()];
        let mut rem: Vec<u32> = vec![];
        for i in (0..a.len()).rev() {
            rem.insert(0, a[i]);
            while rem.last() == Some(&0) {
                rem.pop();
            }
            if rem.len() < b.len() {
                continue;
            }
            let mut lo: u64 = 0;
            let mut hi: u64 = BASE - 1;
            while lo < hi {
                let mid = (lo + hi) / 2 + (lo + hi) % 2;
                let prod = Big::mul_small_abs(b, mid as u32);
                let at_most = rem
                    .len()
                    .cmp(&prod.len())
                    .then_with(|| rem.iter().rev().cmp(prod.iter().rev()));
                if at_most != Ordering::Less {
                    lo = mid;
                } else {
                    hi = mid - 1;
                }
            }
            q[i] = lo as u32;
            let prod = Big::mul_small_abs(b, lo as u32);
            rem = Big::sub_abs(&rem, &prod);
        }
        while q.last() == Some(&0) {
            q.pop();
        }
        while rem.last() == Some(&0) {
            rem.pop();
        }
        (q, rem)
    }
    fn add(&self, other: &Self) -> Self {
        let mut out = if self.neg == other.neg {
            Self {
                neg: self.neg,
                limbs: Self::add_abs(&self.limbs, &other.limbs),
            }
        } else {
            match self.cmp_abs(other) {
                Ordering::Less => Self {
                    neg: other.neg,
                    limbs: Self::sub_abs(&other.limbs, &self.limbs),
                },
                Ordering::Equal => Self::zero(),
                Ordering::Greater => Self {
                    neg: self.neg,
                    limbs: Self::sub_abs(&self.limbs, &other.limbs),
                },
            }
        };
        out.normalize();
        out.check_limit();
        out
    }
    fn neg(&self) -> Self {
        if self.limbs.is_empty() {
            return Self::zero();
        }
        Self {
            neg: !self.neg,
            limbs: self.limbs.clone(),
        }
    }
    fn sub(&self, other: &Self) -> Self {
        self.add(&other.neg())
    }
    fn mul(&self, other: &Self) -> Self {
        if self.limbs.is_empty() || other.limbs.is_empty() {
            return Self::zero();
        }
        let mut out = Self {
            neg: self.neg != other.neg,
            limbs: Self::mul_abs(&self.limbs, &other.limbs),
        };
        out.normalize();
        out.check_limit();
        out
    }
    fn div_rem(&self, other: &Self) -> (Self, Self) {
        if other.limbs.is_empty() {
            fault("division by zero");
        }
        let (q, r) = Self::div_rem_abs(&self.limbs, &other.limbs);
        let mut quotient = Self {
            neg: self.neg != other.neg,
            limbs: q,
        };
        let mut remainder = Self {
            neg: self.neg,
            limbs: r,
        };
        quotient.normalize();
        remainder.normalize();
        (quotient, remainder)
    }
    fn parse(s: &str) -> Result<Self, &'static str> {
        let (neg, digits) = if let Some(rest) = s.strip_prefix('-') {
            (true, rest)
        } else if let Some(rest) = s.strip_prefix('+') {
            (false, rest)
        } else {
            (false, s)
        };
        if digits.is_empty() || !digits.bytes().all(|b| b.is_ascii_digit()) {
            return Err("expected decimal digits");
        }
        let digits = digits.trim_start_matches('0');
        if digits.is_empty() {
            return Ok(Self::zero());
        }
        if digits.len() > MAX_LIMBS * 9 {
            fault("integer limit exceeded");
        }
        let bytes = digits.as_bytes();
        let mut limbs = vec![];
        let mut end = bytes.len();
        while end > 0 {
            let start = end.saturating_sub(9);
            let mut chunk: u32 = 0;
            for b in &bytes[start..end] {
                chunk = chunk * 10 + (b - b'0') as u32;
            }
            limbs.push(chunk);
            end = start;
        }
        let mut value = Self { neg, limbs };
        value.normalize();
        value.check_limit();
        Ok(value)
    }
    fn text(&self) -> String {
        if self.limbs.is_empty() {
            return "0".into();
        }
        let mut out = String::new();
        if self.neg {
            out.push('-');
        }
        let mut iter = self.limbs.iter().rev();
        if let Some(first) = iter.next() {
            out.push_str(&first.to_string());
        }
        for limb in iter {
            out.push_str(&format!("{limb:09}"));
        }
        out
    }
}

trait OrderExt {
    fn map_ordering(self, reverse: bool) -> Ordering;
}
impl OrderExt for Ordering {
    fn map_ordering(self, reverse: bool) -> Ordering {
        if reverse { self.reverse() } else { self }
    }
}

fn is_small(value: u64) -> bool {
    value & 1 == 1
}
fn decode_small(value: u64) -> i64 {
    (value as i64) >> 1
}
fn encode_small(value: i64) -> u64 {
    ((value as u64) << 1) | 1
}
fn encode_big(value: Big) -> u64 {
    if let Some(n) = value.to_small() {
        return encode_small(n);
    }
    value.check_limit();
    if value.limbs.is_empty() {
        return encode_small(0);
    }
    alloc_big_box(value)
}
fn to_big(value: u64) -> Big {
    if is_small(value) {
        Big::from_i128(decode_small(value) as i128)
    } else if value == 0 {
        fault("invalid integer value");
    } else {
        unsafe { (&*(value as *const Big)).clone() }
    }
}
fn decode(value: u64) -> Big {
    to_big(value)
}
fn small_or_big(value: Big) -> u64 {
    encode_big(value)
}

fn small_binary_big(lhs: u64, rhs: u64, op: impl FnOnce(&Big, &Big) -> Big) -> u64 {
    let a = decode(lhs);
    let b = decode(rhs);
    small_or_big(op(&a, &b))
}
fn add_small(lhs: u64, rhs: u64) -> Option<u64> {
    if !(is_small(lhs) && is_small(rhs)) {
        return None;
    }
    let value = decode_small(lhs) as i128 + decode_small(rhs) as i128;
    if (SMALL_MIN as i128..=SMALL_MAX as i128).contains(&value) {
        Some(encode_small(value as i64))
    } else {
        Some(encode_big(Big::from_i128(value)))
    }
}
fn sub_small(lhs: u64, rhs: u64) -> Option<u64> {
    if !(is_small(lhs) && is_small(rhs)) {
        return None;
    }
    let value = decode_small(lhs) as i128 - decode_small(rhs) as i128;
    if (SMALL_MIN as i128..=SMALL_MAX as i128).contains(&value) {
        Some(encode_small(value as i64))
    } else {
        Some(encode_big(Big::from_i128(value)))
    }
}
fn mul_small(lhs: u64, rhs: u64) -> Option<u64> {
    if !(is_small(lhs) && is_small(rhs)) {
        return None;
    }
    let value = decode_small(lhs) as i128 * decode_small(rhs) as i128;
    if (SMALL_MIN as i128..=SMALL_MAX as i128).contains(&value) {
        Some(encode_small(value as i64))
    } else {
        Some(encode_big(Big::from_i128(value)))
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_neg(value: u64) -> u64 {
    if is_small(value) {
        let n = decode_small(value);
        if (-SMALL_MAX..=SMALL_MAX).contains(&(-n)) {
            return encode_small(-n);
        }
    }
    encode_big(decode(value).neg())
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_add(a: u64, b: u64) -> u64 {
    if let Some(v) = add_small(a, b) {
        return v;
    }
    small_or_big(decode(a).add(&decode(b)))
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_sub(a: u64, b: u64) -> u64 {
    if let Some(v) = sub_small(a, b) {
        return v;
    }
    small_or_big(decode(a).sub(&decode(b)))
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_mul(a: u64, b: u64) -> u64 {
    if let Some(v) = mul_small(a, b) {
        return v;
    }
    small_or_big(decode(a).mul(&decode(b)))
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_div(a: u64, b: u64) -> u64 {
    if is_small(b) && decode_small(b) == 0 || b == 0 {
        fault("division by zero");
    }
    if is_small(a) && is_small(b) {
        let x = decode_small(a);
        let y = decode_small(b);
        return encode_big(Big::from_i128((x / y) as i128));
    }
    let (q, _) = decode(a).div_rem(&decode(b));
    small_or_big(q)
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_rem(a: u64, b: u64) -> u64 {
    if is_small(b) && decode_small(b) == 0 || b == 0 {
        fault("division by zero");
    }
    if is_small(a) && is_small(b) {
        let x = decode_small(a);
        let y = decode_small(b);
        return encode_small(x % y);
    }
    let (_, r) = decode(a).div_rem(&decode(b));
    small_or_big(r)
}
fn compare(a: u64, b: u64) -> Ordering {
    if is_small(a) && is_small(b) {
        decode_small(a).cmp(&decode_small(b))
    } else {
        decode(a).cmp(&decode(b))
    }
}
fn bool_value(value: bool) -> u64 {
    if value { 1 } else { 0 }
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_eq_i(a: u64, b: u64) -> u64 {
    bool_value(compare(a, b) == Ordering::Equal)
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_ne_i(a: u64, b: u64) -> u64 {
    bool_value(compare(a, b) != Ordering::Equal)
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_lt(a: u64, b: u64) -> u64 {
    bool_value(compare(a, b) == Ordering::Less)
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_le(a: u64, b: u64) -> u64 {
    bool_value(compare(a, b) != Ordering::Greater)
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_gt(a: u64, b: u64) -> u64 {
    bool_value(compare(a, b) == Ordering::Greater)
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_ge(a: u64, b: u64) -> u64 {
    bool_value(compare(a, b) != Ordering::Less)
}

#[repr(C)]
// Layout is shared with the Cranelift-generated code for proven index
// elision (len at offset 0, data at offset 8). Keep it explicit.
#[repr(C)]
struct AxiomArray {
    len: u64,
    data: *mut u64,
}
const _: () = {
    assert!(core::mem::offset_of!(AxiomArray, len) == 0);
    assert!(core::mem::offset_of!(AxiomArray, data) == 8);
};

fn make_array(values: Vec<u64>) -> u64 {
    alloc_array_values(values)
}
fn array_ref(ptr: u64) -> &'static AxiomArray {
    if ptr == 0 {
        fault("invalid array value");
    }
    unsafe { &*(ptr as *const AxiomArray) }
}
fn decode_index(value: u64) -> usize {
    let n = if is_small(value) {
        decode_small(value) as i128
    } else {
        let big = decode(value);
        match big.to_small() {
            Some(n) => n as i128,
            None => fault("array index is too large"),
        }
    };
    if n < 0 {
        fault("negative array index");
    }
    usize::try_from(n).unwrap_or_else(|_| fault("array index is too large"))
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_array_len(ptr: u64) -> u64 {
    encode_small(array_ref(ptr).len as i64)
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_array_get(ptr: u64, index: u64) -> u64 {
    let arr = array_ref(ptr);
    let i = decode_index(index);
    if i >= arr.len as usize {
        fault("array index out of bounds");
    }
    unsafe { *arr.data.add(i) }
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_array_set(ptr: u64, index: u64, value: u64) -> u64 {
    let arr = array_ref(ptr);
    let i = decode_index(index);
    if i >= arr.len as usize {
        fault("array index out of bounds");
    }
    unsafe {
        *arr.data.add(i) = value;
    }
    0
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_fail() -> u64 {
    fault("assertion failed");
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_alloc(bytes: u64) -> u64 {
    if bytes == 0 || bytes % 8 != 0 {
        fault("invalid allocation size");
    }
    let words = (bytes / 8) as usize;
    alloc_raw_words(words) as u64
}

fn make_text(text: String) -> u64 {
    alloc_text_box(text)
}
fn text_ref(ptr: u64) -> &'static str {
    if ptr == 0 {
        fault("invalid text value");
    }
    unsafe { (*(ptr as *const String)).as_str() }
}
fn make_bytes(value: Vec<u8>) -> u64 {
    alloc_bytes_box(value)
}
fn bytes_ref(ptr: u64) -> &'static [u8] {
    if ptr == 0 {
        fault("invalid bytes value");
    }
    unsafe { (*(ptr as *const Vec<u8>)).as_slice() }
}
fn encode_count(n: usize) -> u64 {
    if n <= SMALL_MAX as usize {
        encode_small(n as i64)
    } else {
        let big = Big::parse(&n.to_string()).unwrap_or_else(|_| fault("text length too large"));
        encode_big(big)
    }
}
fn make_tagged(tag: u64, payload: u64) -> u64 {
    let ptr = alloc_raw_words(2);
    unsafe {
        *ptr = tag;
        *ptr.add(1) = payload;
    }
    ptr as u64
}
fn int_text(value: u64) -> String {
    if is_small(value) {
        decode_small(value).to_string()
    } else if value == 0 {
        "0".into()
    } else {
        decode(value).text()
    }
}
fn write_stdout(bytes: &[u8]) {
    let mut out = std::io::stdout().lock();
    if out.write_all(bytes).is_err() || out.flush().is_err() {
        fault("stdout write failed");
    }
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_text_literal(id: u64) -> u64 {
    let text = TEXT_LITERALS
        .get(id as usize)
        .copied()
        .unwrap_or_else(|| fault("invalid text literal id"));
    make_text(text.to_string())
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_text_len(ptr: u64) -> u64 {
    encode_count(text_ref(ptr).chars().count())
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_text_slice(ptr: u64, lo: u64, hi: u64) -> u64 {
    let lower = decode_index(lo);
    let upper = decode_index(hi);
    let chars: Vec<char> = text_ref(ptr).chars().collect();
    if lower > upper || upper > chars.len() {
        fault("text slice out of bounds");
    }
    make_text(chars[lower..upper].iter().collect())
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_text_slice_unchecked(ptr: u64, lo: u64, hi: u64) -> u64 {
    let lower = decode_small(lo) as usize;
    let upper = decode_small(hi) as usize;
    let chars: Vec<char> = text_ref(ptr).chars().collect();
    make_text(chars[lower..upper].iter().collect())
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_text_eq(a: u64, b: u64) -> u64 {
    bool_value(text_ref(a) == text_ref(b))
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_text_ne(a: u64, b: u64) -> u64 {
    bool_value(text_ref(a) != text_ref(b))
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_text_lt(a: u64, b: u64) -> u64 {
    bool_value(text_ref(a) < text_ref(b))
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_text_le(a: u64, b: u64) -> u64 {
    bool_value(text_ref(a) <= text_ref(b))
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_text_gt(a: u64, b: u64) -> u64 {
    bool_value(text_ref(a) > text_ref(b))
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_text_ge(a: u64, b: u64) -> u64 {
    bool_value(text_ref(a) >= text_ref(b))
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_text_concat(a: u64, b: u64) -> u64 {
    make_text(format!("{}{}", text_ref(a), text_ref(b)))
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_text_starts_with(a: u64, b: u64) -> u64 {
    bool_value(text_ref(a).starts_with(text_ref(b)))
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_text_trim(ptr: u64) -> u64 {
    make_text(text_ref(ptr).trim().to_string())
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_parse_int(ptr: u64) -> u64 {
    match Big::parse(text_ref(ptr)) {
        Ok(value) => make_tagged(0, encode_big(value)),
        Err(message) => make_tagged(1, make_text(message.to_string())),
    }
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_parse_bool(ptr: u64) -> u64 {
    match text_ref(ptr) {
        "true" => make_tagged(0, 1),
        "false" => make_tagged(0, 0),
        _ => make_tagged(1, make_text("expected true or false".into())),
    }
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_int_to_text(value: u64) -> u64 {
    make_text(int_text(value))
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_read_line(_unused: u64) -> u64 {
    let stdin = std::io::stdin();
    let mut lock = stdin.lock();
    let mut line = String::new();
    match lock.read_line(&mut line) {
        Ok(0) => axiom_make_none(0),
        Ok(_) => {
            if let Some(stripped) = line.strip_suffix('\n') {
                line = stripped.to_string();
            }
            if let Some(stripped) = line.strip_suffix('\r') {
                line = stripped.to_string();
            }
            axiom_make_some(make_text(line))
        }
        Err(_) => fault("stdin read failed"),
    }
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_print_text(ptr: u64) -> u64 {
    write_stdout(text_ref(ptr).as_bytes());
    0
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_println_text(ptr: u64) -> u64 {
    let mut bytes = text_ref(ptr).as_bytes().to_vec();
    bytes.push(b'\n');
    write_stdout(&bytes);
    0
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_println_int(value: u64) -> u64 {
    let mut bytes = int_text(value).into_bytes();
    bytes.push(b'\n');
    write_stdout(&bytes);
    0
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_println_bool(value: u64) -> u64 {
    write_stdout(if value == 0 { b"false\n" } else { b"true\n" });
    0
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_read_file(path: u64) -> u64 {
    match std::fs::read_to_string(text_ref(path)) {
        Ok(text) => make_text(text),
        Err(_) => fault("cannot read file"),
    }
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_write_file(path: u64, content: u64) -> u64 {
    if std::fs::write(text_ref(path), text_ref(content).as_bytes()).is_err() {
        fault("cannot write file");
    }
    0
}
fn monotonic_epoch() -> Instant {
    static EPOCH: std::sync::OnceLock<Instant> = std::sync::OnceLock::new();
    *EPOCH.get_or_init(Instant::now)
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_now_ms(_unused: u64) -> u64 {
    let elapsed = monotonic_epoch().elapsed().as_millis();
    encode_big(Big::from_i128(elapsed as i128))
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_sleep_ms(value: u64) -> u64 {
    let duration = decode(value);
    if duration.neg {
        fault("sleep_ms duration must be non-negative");
    }
    let Some(ms) = duration.to_small() else {
        fault("sleep_ms duration is too large");
    };
    if ms < 0 {
        fault("sleep_ms duration must be non-negative");
    }
    if TASK_ID.with(|c| c.get()) != 0 {
        let me = current_task_id();
        {
            let mut rt = run_rt();
            let deadline = Instant::now() + Duration::from_millis(ms as u64);
            rt.timers.push((deadline, me));
        }
        block_current();
        let mut rt = run_rt();
        rt.timers.retain(|(_, id)| *id != me);
        return 0;
    }
    std::thread::sleep(Duration::from_millis(ms as u64));
    0
}
thread_local! {
    static RANDOM_STATE: Cell<u64> = const { Cell::new(0) };
}
fn random_seed() -> u64 {
    if let Ok(text) = std::env::var("AXIOM_RANDOM_SEED")
        && let Ok(seed) = text.trim().parse::<u64>()
        && seed != 0
    {
        return seed;
    }
    let nanos = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|duration| duration.as_nanos() as u64)
        .unwrap_or(0);
    let seed = nanos ^ ((std::process::id() as u64) << 32);
    if seed == 0 { 0x9e3779b97f4a7c15 } else { seed }
}
fn random_next_u64() -> u64 {
    RANDOM_STATE.with(|cell| {
        let mut state = cell.get();
        if state == 0 {
            state = random_seed();
        }
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        cell.set(state);
        state.wrapping_mul(0x2545_f491_4f6c_dd1d)
    })
}
fn random_big_below(bound: &Big) -> Big {
    let limbs = bound.limbs.len();
    let top = bound.limbs[limbs - 1];
    loop {
        let mut candidate = Big {
            neg: false,
            limbs: vec![0; limbs],
        };
        for limb in candidate.limbs.iter_mut().take(limbs - 1) {
            *limb = (random_next_u64() % BASE) as u32;
        }
        candidate.limbs[limbs - 1] = (random_next_u64() % (top as u64 + 1)) as u32;
        candidate.normalize();
        if candidate.cmp(bound) == Ordering::Less {
            return candidate;
        }
    }
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_random_bounded(value: u64) -> u64 {
    let bound = decode(value);
    if bound.neg || bound.limbs.is_empty() {
        fault("random_bounded bound must be positive");
    }
    encode_big(random_big_below(&bound))
}
#[derive(Clone)]
struct ScheduledEvent {
    id: Big,
    due: Big,
    payload: String,
}
struct SchedulerRuntime {
    next_handle: u64,
    queues: BTreeMap<u64, Vec<ScheduledEvent>>,
}
thread_local! {
    static SCHEDULERS: RefCell<SchedulerRuntime> = RefCell::new(SchedulerRuntime {
        next_handle: 1,
        queues: BTreeMap::new(),
    });
}
fn scheduler_handle(value: u64) -> Option<u64> {
    if !is_small(value) {
        return None;
    }
    let handle = decode_small(value);
    if handle > 0 { Some(handle as u64) } else { None }
}
fn scheduler_positive(value: u64, message: &str) -> Big {
    let id = decode(value);
    if id.neg || id.limbs.is_empty() {
        fault(message);
    }
    id
}
fn scheduler_nonnegative(value: u64, message: &str) -> Big {
    let time = decode(value);
    if time.neg {
        fault(message);
    }
    time
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_scheduler_new(_unused: u64) -> u64 {
    SCHEDULERS.with(|cell| {
        let mut state = cell.borrow_mut();
        let handle = state.next_handle;
        state.next_handle += 1;
        state.queues.insert(handle, Vec::new());
        encode_small(handle as i64)
    })
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_scheduler_schedule(
    handle: u64,
    event_id: u64,
    due_ms: u64,
    payload: u64,
) -> u64 {
    let Some(handle) = scheduler_handle(handle) else {
        return bool_value(false);
    };
    let event_id = scheduler_positive(event_id, "scheduler event id must be positive");
    let due = scheduler_nonnegative(due_ms, "scheduler due time must be non-negative");
    let payload = text_ref(payload).to_string();
    let inserted = SCHEDULERS.with(|cell| {
        let mut state = cell.borrow_mut();
        let Some(queue) = state.queues.get_mut(&handle) else {
            return false;
        };
        if queue
            .iter()
            .any(|event| event.id.cmp(&event_id) == Ordering::Equal)
        {
            return false;
        }
        queue.push(ScheduledEvent {
            id: event_id,
            due,
            payload,
        });
        true
    });
    bool_value(inserted)
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_scheduler_cancel(handle: u64, event_id: u64) -> u64 {
    let Some(handle) = scheduler_handle(handle) else {
        return bool_value(false);
    };
    let event_id = scheduler_positive(event_id, "scheduler event id must be positive");
    let removed = SCHEDULERS.with(|cell| {
        let mut state = cell.borrow_mut();
        let Some(queue) = state.queues.get_mut(&handle) else {
            return false;
        };
        if let Some(position) = queue
            .iter()
            .position(|event| event.id.cmp(&event_id) == Ordering::Equal)
        {
            queue.remove(position);
            true
        } else {
            false
        }
    });
    bool_value(removed)
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_scheduler_next_due(handle: u64, now_ms: u64) -> u64 {
    let Some(handle) = scheduler_handle(handle) else {
        return axiom_make_none(0);
    };
    let now = scheduler_nonnegative(now_ms, "scheduler now must be non-negative");
    let next_id = SCHEDULERS.with(|cell| {
        let state = cell.borrow();
        let Some(queue) = state.queues.get(&handle) else {
            return None;
        };
        let mut best: Option<&ScheduledEvent> = None;
        for event in queue {
            if event.due.cmp(&now) == Ordering::Greater {
                continue;
            }
            let replace = match best {
                None => true,
                Some(current) => match event.due.cmp(&current.due) {
                    Ordering::Less => true,
                    Ordering::Equal => event.id.cmp(&current.id) == Ordering::Less,
                    Ordering::Greater => false,
                },
            };
            if replace {
                best = Some(event);
            }
        }
        best.map(|event| event.id.clone())
    });
    match next_id {
        Some(id) => axiom_make_some(encode_big(id)),
        None => axiom_make_none(0),
    }
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_scheduler_take(handle: u64, event_id: u64) -> u64 {
    let Some(handle) = scheduler_handle(handle) else {
        return axiom_make_none(0);
    };
    let event_id = scheduler_positive(event_id, "scheduler event id must be positive");
    let payload = SCHEDULERS.with(|cell| {
        let mut state = cell.borrow_mut();
        let Some(queue) = state.queues.get_mut(&handle) else {
            return None;
        };
        let position = queue
            .iter()
            .position(|event| event.id.cmp(&event_id) == Ordering::Equal)?;
        Some(queue.remove(position).payload)
    });
    match payload {
        Some(payload) => axiom_make_some(make_text(payload)),
        None => axiom_make_none(0),
    }
}
#[derive(Clone)]
struct NetworkResponseCache {
    status: i64,
    headers: Vec<(String, String)>,
    body: String,
}
struct NetworkRuntimeState {
    requests_sent: usize,
    cache: BTreeMap<String, NetworkResponseCache>,
}
thread_local! {
    static NETWORK_STATE: RefCell<NetworkRuntimeState> = RefCell::new(NetworkRuntimeState {
        requests_sent: 0,
        cache: BTreeMap::new(),
    });
}
fn env_usize(name: &str, default: usize) -> usize {
    std::env::var(name)
        .ok()
        .and_then(|value| value.trim().parse::<usize>().ok())
        .unwrap_or(default)
}
fn network_request_parts(req: u64) -> (String, String, Vec<(String, String)>, String, u64, String) {
    if req == 0 {
        fault("invalid NetworkRequest value");
    }
    let fields = req as *const u64;
    let method = text_ref(unsafe { *fields.add(0) }).to_string();
    let url = text_ref(unsafe { *fields.add(1) }).to_string();
    let headers_value = unsafe { *fields.add(2) };
    let body = text_ref(unsafe { *fields.add(3) }).to_string();
    let timeout_word = unsafe { *fields.add(4) };
    let key = text_ref(unsafe { *fields.add(5) }).to_string();
    if method.is_empty() || url.is_empty() {
        fault("NetworkRequest invariant violated: method and url must be non-empty");
    }
    if !is_small(timeout_word) {
        fault("NetworkRequest invariant violated: timeout_ms must be a positive small integer");
    }
    let timeout_ms = decode_small(timeout_word);
    if timeout_ms <= 0 {
        fault("NetworkRequest invariant violated: timeout_ms must be positive");
    }
    let headers_array = array_ref(headers_value);
    if headers_array.len % 2 != 0 {
        fault("corrupt headers map");
    }
    let mut headers = Vec::with_capacity((headers_array.len / 2) as usize);
    for pair in 0..(headers_array.len / 2) as usize {
        let name = text_ref(unsafe { *headers_array.data.add(pair * 2) }).to_string();
        let value = text_ref(unsafe { *headers_array.data.add(pair * 2 + 1) }).to_string();
        headers.push((name, value));
    }
    (method, url, headers, body, timeout_ms as u64, key)
}
fn network_attempt(
    method: &str,
    url: &str,
    headers: &[(String, String)],
    body: &str,
    timeout_ms: u64,
) -> Result<NetworkResponseCache, netclient::NetError> {
    let max_requests = env_usize("AXIOM_NETWORK_MAX_REQUESTS", 100_000);
    let allowed = NETWORK_STATE.with(|cell| {
        let mut state = cell.borrow_mut();
        if state.requests_sent >= max_requests {
            false
        } else {
            state.requests_sent += 1;
            true
        }
    });
    if !allowed {
        return Err(netclient::NetError::LimitExceeded);
    }
    let limits = netclient::env_limits();
    let response = netclient::request(method, url, headers, body, timeout_ms, &limits)?;
    Ok(NetworkResponseCache {
        status: response.status,
        headers: response.headers,
        body: response.body,
    })
}
fn network_cached(key: &str) -> Option<NetworkResponseCache> {
    if key.is_empty() {
        return None;
    }
    NETWORK_STATE.with(|cell| cell.borrow().cache.get(key).cloned())
}
fn network_store(key: &str, response: &NetworkResponseCache) {
    if key.is_empty() {
        return;
    }
    NETWORK_STATE.with(|cell| {
        cell.borrow_mut().cache.insert(key.to_string(), response.clone());
    });
}
fn network_headers_value(headers: &[(String, String)]) -> u64 {
    let mut words = Vec::with_capacity(headers.len() * 2);
    for (name, value) in headers {
        words.push(make_text(name.clone()));
        words.push(make_text(value.clone()));
    }
    make_array(words)
}
fn network_ok_value(response: &NetworkResponseCache) -> u64 {
    let record = alloc_raw_words(3);
    unsafe {
        *record.add(0) = encode_small(response.status);
        *record.add(1) = network_headers_value(&response.headers);
        *record.add(2) = make_bytes(response.body.clone().into_bytes());
    }
    make_tagged(0, record as u64)
}
fn network_err_value(error: &netclient::NetError) -> u64 {
    let (tag, payload) = match error {
        netclient::NetError::Timeout => (0u64, None),
        netclient::NetError::Unavailable => (1u64, None),
        netclient::NetError::Protocol(message) => (2u64, Some(message.clone())),
        netclient::NetError::LimitExceeded => (3u64, None),
    };
    let enum_ptr = match payload {
        Some(message) => {
            let ptr = alloc_raw_words(2);
            unsafe {
                *ptr.add(0) = tag;
                *ptr.add(1) = make_text(message);
            }
            ptr
        }
        None => {
            let ptr = alloc_raw_words(1);
            unsafe {
                *ptr.add(0) = tag;
            }
            ptr
        }
    };
    make_tagged(1, enum_ptr as u64)
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_network_request(req: u64) -> u64 {
    let (method, url, headers, body, timeout_ms, key) = network_request_parts(req);
    if let Some(cached) = network_cached(&key) {
        return network_ok_value(&cached);
    }
    match network_attempt(&method, &url, &headers, &body, timeout_ms) {
        Ok(response) => {
            network_store(&key, &response);
            network_ok_value(&response)
        }
        Err(error) => network_err_value(&error),
    }
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_network_retry(req: u64, max_attempts: u64) -> u64 {
    let (method, url, headers, body, timeout_ms, key) = network_request_parts(req);
    if !is_small(max_attempts) {
        fault("network_retry max_attempts must be a positive small integer");
    }
    let limit = decode_small(max_attempts);
    if limit < 1 {
        fault("network_retry precondition violated: max_attempts must be positive");
    }
    if key.is_empty() {
        fault("network_retry precondition violated: idempotency_key must be non-empty");
    }
    if let Some(cached) = network_cached(&key) {
        return network_ok_value(&cached);
    }
    let mut last_error = netclient::NetError::Unavailable;
    for _attempt in 0..limit {
        match network_attempt(&method, &url, &headers, &body, timeout_ms) {
            Ok(response) => {
                network_store(&key, &response);
                return network_ok_value(&response);
            }
            Err(error @ (netclient::NetError::Timeout | netclient::NetError::Unavailable)) => {
                last_error = error;
            }
            Err(error) => return network_err_value(&error),
        }
    }
    network_err_value(&last_error)
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_array_slice(ptr: u64, lo: u64, hi: u64) -> u64 {
    let arr = array_ref(ptr);
    let lower = decode_index(lo);
    let upper = decode_index(hi);
    if lower > upper || upper > arr.len as usize {
        fault("array slice out of bounds");
    }
    let values = unsafe {
        std::slice::from_raw_parts(arr.data, arr.len as usize)[lower..upper].to_vec()
    };
    make_array(values)
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_array_slice_unchecked(ptr: u64, lo: u64, hi: u64) -> u64 {
    let arr = array_ref(ptr);
    let lower = decode_small(lo) as usize;
    let upper = decode_small(hi) as usize;
    let values = unsafe {
        std::slice::from_raw_parts(arr.data, arr.len as usize)[lower..upper].to_vec()
    };
    make_array(values)
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_make_some(value: u64) -> u64 {
    make_tagged(1, value)
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_make_none(_unused: u64) -> u64 {
    make_tagged(0, 0)
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_make_ok(value: u64) -> u64 {
    make_tagged(0, value)
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_make_err(value: u64) -> u64 {
    make_tagged(1, value)
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_text_index_of(haystack: u64, needle: u64) -> u64 {
    let hay = text_ref(haystack);
    let needle = text_ref(needle);
    if needle.is_empty() {
        return encode_small(0);
    }
    match hay.find(needle) {
        Some(byte_index) => encode_count(hay[..byte_index].chars().count()),
        None => encode_small(-1),
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_text_ends_with(text: u64, suffix: u64) -> u64 {
    bool_value(text_ref(text).ends_with(text_ref(suffix)))
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_text_split(text: u64, separator: u64) -> u64 {
    let source = text_ref(text);
    let sep = text_ref(separator);
    let parts: Vec<u64> = if sep.is_empty() {
        vec![make_text(source.to_string())]
    } else {
        source.split(sep).map(|part| make_text(part.to_string())).collect()
    };
    make_array(parts)
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_text_join(parts: u64, separator: u64) -> u64 {
    let arr = array_ref(parts);
    let sep = text_ref(separator);
    let mut pieces = Vec::with_capacity(arr.len as usize);
    for i in 0..arr.len as usize {
        let value = unsafe { *arr.data.add(i) };
        pieces.push(text_ref(value).to_string());
    }
    make_text(pieces.join(sep))
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_list_empty() -> u64 {
    make_array(vec![])
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_list_singleton(value: u64) -> u64 {
    make_array(vec![value])
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_list_prepend(value: u64, list: u64) -> u64 {
    let arr = array_ref(list);
    let mut values = Vec::with_capacity(arr.len as usize + 1);
    values.push(value);
    for i in 0..arr.len as usize {
        values.push(unsafe { *arr.data.add(i) });
    }
    make_array(values)
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_list_append(left: u64, right: u64) -> u64 {
    let a = array_ref(left);
    let b = array_ref(right);
    let mut values = Vec::with_capacity((a.len + b.len) as usize);
    for i in 0..a.len as usize {
        values.push(unsafe { *a.data.add(i) });
    }
    for i in 0..b.len as usize {
        values.push(unsafe { *b.data.add(i) });
    }
    make_array(values)
}

fn list_values(list: u64) -> Vec<u64> {
    let arr = array_ref(list);
    let mut values = Vec::with_capacity(arr.len as usize);
    for i in 0..arr.len as usize {
        values.push(unsafe { *arr.data.add(i) });
    }
    values
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_list_head(list: u64) -> u64 {
    let values = list_values(list);
    match values.first() {
        Some(&first) => axiom_make_some(first),
        None => axiom_make_none(0),
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_list_tail(list: u64) -> u64 {
    let values = list_values(list);
    if values.len() <= 1 {
        make_array(vec![])
    } else {
        make_array(values[1..].to_vec())
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_list_reverse(list: u64) -> u64 {
    let mut values = list_values(list);
    values.reverse();
    make_array(values)
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_list_slice(list: u64, lo: u64, hi: u64) -> u64 {
    let lower = decode_index(lo);
    let upper = decode_index(hi);
    let values = list_values(list);
    if lower > upper || upper > values.len() {
        fault("list slice out of bounds");
    }
    make_array(values[lower..upper].to_vec())
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_list_slice_unchecked(list: u64, lo: u64, hi: u64) -> u64 {
    let lower = decode_index(lo);
    let upper = decode_index(hi);
    let values = list_values(list);
    make_array(values[lower..upper].to_vec())
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_list_contains(list: u64, item: u64, desc: u64) -> u64 {
    let values = list_values(list);
    let found = values
        .iter()
        .any(|&value| value_eq(desc as u32, value, item));
    bool_value(found)
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_list_index_of(list: u64, item: u64, desc: u64) -> u64 {
    let values = list_values(list);
    for (index, &value) in values.iter().enumerate() {
        if value_eq(desc as u32, value, item) {
            return encode_count(index);
        }
    }
    encode_small(-1)
}

fn optional_index(value: u64) -> Option<usize> {
    let n = if is_small(value) {
        decode_small(value)
    } else {
        decode(value).to_small()?
    };
    usize::try_from(n).ok()
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_list_insert(list: u64, idx: u64, item: u64) -> u64 {
    let Some(index) = optional_index(idx) else {
        return axiom_make_none(0);
    };
    let mut values = list_values(list);
    if index > values.len() {
        return axiom_make_none(0);
    }
    values.insert(index, item);
    axiom_make_some(make_array(values))
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_list_remove(list: u64, idx: u64) -> u64 {
    let Some(index) = optional_index(idx) else {
        return axiom_make_none(0);
    };
    let mut values = list_values(list);
    if index >= values.len() {
        return axiom_make_none(0);
    }
    values.remove(index);
    axiom_make_some(make_array(values))
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_list_sort(list: u64, desc: u64) -> u64 {
    let mut values = list_values(list);
    let d = desc_of(desc as u32);
    match d.kind {
        1 => values.sort_by(|&a, &b| compare(a, b)),
        2 => values.sort_by(|&a, &b| text_ref(a).cmp(text_ref(b))),
        _ => fault("list_sort expects Integer or Text elements"),
    }
    make_array(values)
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_array_to_list(array: u64) -> u64 {
    make_array(list_values(array))
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_list_to_array(list: u64) -> u64 {
    make_array(list_values(list))
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_map_empty() -> u64 {
    make_array(vec![])
}

fn map_key_eq(desc: u64, a: u64, b: u64) -> bool {
    value_eq(desc as u32, a, b)
}

fn map_values(map: u64) -> Vec<u64> {
    let arr = array_ref(map);
    let len = arr.len as usize;
    if len % 2 != 0 {
        fault("corrupt map value");
    }
    let mut values = Vec::with_capacity(len);
    for i in 0..len {
        values.push(unsafe { *arr.data.add(i) });
    }
    values
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_map_put(map: u64, key: u64, value: u64, desc: u64) -> u64 {
    let mut values = map_values(map);
    let len = values.len();
    let mut replaced = false;
    for pair in (0..len).step_by(2) {
        if map_key_eq(desc, values[pair], key) {
            values[pair + 1] = value;
            replaced = true;
            break;
        }
    }
    if !replaced {
        values.push(key);
        values.push(value);
    }
    make_array(values)
}

fn map_put_text(map: u64, key: u64, value: u64) -> u64 {
    let mut values = map_values(map);
    let mut replaced = false;
    for pair in (0..values.len()).step_by(2) {
        if text_ref(values[pair]) == text_ref(key) {
            values[pair + 1] = value;
            replaced = true;
            break;
        }
    }
    if !replaced {
        values.push(key);
        values.push(value);
    }
    make_array(values)
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_map_get(map: u64, key: u64, desc: u64) -> u64 {
    let values = map_values(map);
    for pair in (0..values.len()).step_by(2) {
        if map_key_eq(desc, values[pair], key) {
            return axiom_make_some(values[pair + 1]);
        }
    }
    axiom_make_none(0)
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_map_contains(map: u64, key: u64, desc: u64) -> u64 {
    let values = map_values(map);
    for pair in (0..values.len()).step_by(2) {
        if map_key_eq(desc, values[pair], key) {
            return 1;
        }
    }
    0
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_map_remove(map: u64, key: u64, desc: u64) -> u64 {
    let values = map_values(map);
    let mut out = Vec::with_capacity(values.len());
    let mut removed = false;
    for pair in (0..values.len()).step_by(2) {
        if !removed && map_key_eq(desc, values[pair], key) {
            removed = true;
            continue;
        }
        out.push(values[pair]);
        out.push(values[pair + 1]);
    }
    make_array(out)
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_map_keys(map: u64) -> u64 {
    let values = map_values(map);
    let keys: Vec<u64> = (0..values.len()).step_by(2).map(|i| values[i]).collect();
    make_array(keys)
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_map_values(map: u64) -> u64 {
    let values = map_values(map);
    let vals: Vec<u64> = (0..values.len())
        .step_by(2)
        .map(|i| values[i + 1])
        .collect();
    make_array(vals)
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_map_merge(left: u64, right: u64, desc: u64) -> u64 {
    let mut merged = map_values(left);
    let other = map_values(right);
    for pair in (0..other.len()).step_by(2) {
        let key = other[pair];
        let value = other[pair + 1];
        let mut replaced = false;
        for existing in (0..merged.len()).step_by(2) {
            if map_key_eq(desc, merged[existing], key) {
                merged[existing + 1] = value;
                replaced = true;
                break;
            }
        }
        if !replaced {
            merged.push(key);
            merged.push(value);
        }
    }
    make_array(merged)
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_map_size(map: u64) -> u64 {
    let arr = array_ref(map);
    if arr.len % 2 != 0 {
        fault("corrupt map value");
    }
    encode_count((arr.len / 2) as usize)
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_set_empty() -> u64 {
    make_array(vec![])
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_set_insert(set: u64, key: u64, kind: u64) -> u64 {
    let arr = array_ref(set);
    let len = arr.len as usize;
    let mut values = Vec::with_capacity(len + 1);
    let mut present = false;
    for i in 0..len {
        let candidate = unsafe { *arr.data.add(i) };
        if map_key_eq(kind, candidate, key) {
            present = true;
        }
        values.push(candidate);
    }
    if !present {
        values.push(key);
    }
    make_array(values)
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_set_remove(set: u64, key: u64, kind: u64) -> u64 {
    let arr = array_ref(set);
    let len = arr.len as usize;
    let mut values = Vec::with_capacity(len);
    for i in 0..len {
        let candidate = unsafe { *arr.data.add(i) };
        if !map_key_eq(kind, candidate, key) {
            values.push(candidate);
        }
    }
    make_array(values)
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_set_contains(set: u64, key: u64, kind: u64) -> u64 {
    let arr = array_ref(set);
    let len = arr.len as usize;
    for i in 0..len {
        let candidate = unsafe { *arr.data.add(i) };
        if map_key_eq(kind, candidate, key) {
            return 1;
        }
    }
    0
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_set_size(set: u64) -> u64 {
    let arr = array_ref(set);
    encode_count(arr.len as usize)
}

fn json_leaf(tag: u64, payload: u64) -> u64 {
    let ptr = alloc_raw_words(2);
    unsafe {
        *ptr = tag;
        *ptr.add(1) = payload;
    }
    ptr as u64
}

fn json_null() -> u64 {
    let ptr = alloc_raw_words(1);
    unsafe {
        *ptr = 0;
    }
    ptr as u64
}

fn json_array(items: Vec<u64>) -> u64 {
    let list = make_array(items);
    json_leaf(4, list)
}

fn json_object(map: u64) -> u64 {
    json_leaf(5, map)
}

struct JsonParser {
    chars: Vec<char>,
    pos: usize,
    depth: usize,
}

impl JsonParser {
    fn new(text: &str) -> Self {
        Self {
            chars: text.chars().collect(),
            pos: 0,
            depth: 0,
        }
    }
    fn peek(&self) -> Option<char> {
        self.chars.get(self.pos).copied()
    }
    fn bump(&mut self) -> Option<char> {
        let ch = self.peek()?;
        self.pos += 1;
        Some(ch)
    }
    fn skip_ws(&mut self) {
        while matches!(self.peek(), Some(' ' | '\n' | '\r' | '\t')) {
            self.pos += 1;
        }
    }
    fn err(&self, message: &str) -> String {
        format!("{message} at position {}", self.pos)
    }
    fn expect_word(&mut self, word: &str) -> Result<(), String> {
        for expected in word.chars() {
            if self.bump() != Some(expected) {
                return Err(self.err("invalid literal"));
            }
        }
        Ok(())
    }
    fn parse_hex4(&mut self) -> Result<u32, String> {
        let mut value = 0u32;
        for _ in 0..4 {
            let ch = self.bump().ok_or_else(|| self.err("unterminated unicode escape"))?;
            let digit = ch
                .to_digit(16)
                .ok_or_else(|| self.err("invalid unicode escape"))?;
            value = value * 16 + digit;
        }
        Ok(value)
    }
    fn parse_string(&mut self) -> Result<String, String> {
        if self.bump() != Some('"') {
            return Err(self.err("expected string"));
        }
        let mut out = String::new();
        loop {
            let ch = self.bump().ok_or_else(|| self.err("unterminated string"))?;
            match ch {
                '"' => return Ok(out),
                '\\' => {
                    let esc = self.bump().ok_or_else(|| self.err("unterminated escape"))?;
                    match esc {
                        '"' => out.push('"'),
                        '\\' => out.push('\\'),
                        '/' => out.push('/'),
                        'b' => out.push('\u{8}'),
                        'f' => out.push('\u{c}'),
                        'n' => out.push('\n'),
                        'r' => out.push('\r'),
                        't' => out.push('\t'),
                        'u' => {
                            let high = self.parse_hex4()?;
                            let code = if (0xD800..=0xDBFF).contains(&high) {
                                if self.bump() != Some('\\') || self.bump() != Some('u') {
                                    return Err(self.err("unpaired high surrogate"));
                                }
                                let low = self.parse_hex4()?;
                                if !(0xDC00..=0xDFFF).contains(&low) {
                                    return Err(self.err("invalid low surrogate"));
                                }
                                0x10000 + ((high - 0xD800) << 10) + (low - 0xDC00)
                            } else if (0xDC00..=0xDFFF).contains(&high) {
                                return Err(self.err("unexpected low surrogate"));
                            } else {
                                high
                            };
                            out.push(
                                char::from_u32(code)
                                    .ok_or_else(|| self.err("invalid unicode scalar"))?,
                            );
                        }
                        _ => return Err(self.err("invalid escape")),
                    }
                }
                c if (c as u32) < 0x20 => {
                    return Err(self.err("unescaped control character"));
                }
                c => out.push(c),
            }
        }
    }
    fn parse_number(&mut self) -> Result<u64, String> {
        let start = self.pos;
        if self.peek() == Some('-') {
            self.pos += 1;
        }
        let digits_start = self.pos;
        while matches!(self.peek(), Some(c) if c.is_ascii_digit()) {
            self.pos += 1;
        }
        if self.pos == digits_start {
            return Err(self.err("expected digits"));
        }
        if self.pos - digits_start > 1 && self.chars[digits_start] == '0' {
            return Err(self.err("leading zero"));
        }
        let mut decimal = false;
        if self.peek() == Some('.') {
            decimal = true;
            self.pos += 1;
            let frac_start = self.pos;
            while matches!(self.peek(), Some(c) if c.is_ascii_digit()) {
                self.pos += 1;
            }
            if self.pos == frac_start {
                return Err(self.err("expected digits after decimal point"));
            }
        }
        if matches!(self.peek(), Some('e' | 'E')) {
            decimal = true;
            self.pos += 1;
            if matches!(self.peek(), Some('+' | '-')) {
                self.pos += 1;
            }
            let exp_start = self.pos;
            while matches!(self.peek(), Some(c) if c.is_ascii_digit()) {
                self.pos += 1;
            }
            if self.pos == exp_start {
                return Err(self.err("expected exponent digits"));
            }
        }
        let token: String = self.chars[start..self.pos].iter().collect();
        if decimal {
            match protocol_codec::normalize_json_decimal(&token) {
                Ok(canonical) => Ok(json_leaf(6, make_text(canonical))),
                Err(message) => Err(self.err(&message)),
            }
        } else {
            match Big::parse(&token) {
                Ok(value) => Ok(json_leaf(2, encode_big(value))),
                Err(message) => Err(self.err(message)),
            }
        }
    }
    fn parse_array(&mut self) -> Result<u64, String> {
        self.pos += 1;
        self.depth += 1;
        if self.depth > 512 {
            return Err(self.err("JSON nesting too deep"));
        }
        let mut items = vec![];
        self.skip_ws();
        if self.peek() == Some(']') {
            self.pos += 1;
            self.depth -= 1;
            return Ok(json_array(items));
        }
        loop {
            let value = self.parse_value()?;
            items.push(value);
            self.skip_ws();
            match self.bump() {
                Some(',') => {
                    self.skip_ws();
                    if self.peek() == Some(']') {
                        return Err(self.err("trailing comma"));
                    }
                }
                Some(']') => break,
                _ => return Err(self.err("expected ',' or ']'")),
            }
        }
        self.depth -= 1;
        Ok(json_array(items))
    }
    fn parse_object(&mut self) -> Result<u64, String> {
        self.pos += 1;
        self.depth += 1;
        if self.depth > 512 {
            return Err(self.err("JSON nesting too deep"));
        }
        let mut map = axiom_map_empty();
        self.skip_ws();
        if self.peek() == Some('}') {
            self.pos += 1;
            self.depth -= 1;
            return Ok(json_object(map));
        }
        loop {
            self.skip_ws();
            let key = self.parse_string()?;
            self.skip_ws();
            if self.bump() != Some(':') {
                return Err(self.err("expected ':'"));
            }
            let value = self.parse_value()?;
            let key_value = make_text(key);
            map = map_put_text(map, key_value, value);
            self.skip_ws();
            match self.bump() {
                Some(',') => {
                    self.skip_ws();
                    if self.peek() == Some('}') {
                        return Err(self.err("trailing comma"));
                    }
                }
                Some('}') => break,
                _ => return Err(self.err("expected ',' or '}'")),
            }
        }
        self.depth -= 1;
        Ok(json_object(map))
    }
    fn parse_value(&mut self) -> Result<u64, String> {
        self.skip_ws();
        match self.peek() {
            Some('n') => {
                self.expect_word("null")?;
                Ok(json_null())
            }
            Some('t') => {
                self.expect_word("true")?;
                Ok(json_leaf(1, 1))
            }
            Some('f') => {
                self.expect_word("false")?;
                Ok(json_leaf(1, 0))
            }
            Some('"') => {
                let text = self.parse_string()?;
                Ok(json_leaf(3, make_text(text)))
            }
            Some('[') => self.parse_array(),
            Some('{') => self.parse_object(),
            Some('-' | '0'..='9') => self.parse_number(),
            Some(other) => Err(self.err(&format!("unexpected character {other:?}"))),
            None => Err(self.err("unexpected end of input")),
        }
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_json_parse(text: u64) -> u64 {
    let mut parser = JsonParser::new(text_ref(text));
    let result = (|| -> Result<u64, String> {
        let value = parser.parse_value()?;
        parser.skip_ws();
        if parser.pos != parser.chars.len() {
            return Err(parser.err("trailing characters"));
        }
        Ok(value)
    })();
    match result {
        Ok(value) => make_tagged(0, value),
        Err(message) => make_tagged(1, make_text(message)),
    }
}

fn write_json_string(text: &str, out: &mut String) {
    out.push('"');
    for ch in text.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
}

fn encode_json_value(value: u64, out: &mut String) {
    if value == 0 {
        fault("invalid json value");
    }
    let ptr = value as *const u64;
    let tag = unsafe { *ptr };
    match tag {
        0 => out.push_str("null"),
        1 => {
            let payload = unsafe { *ptr.add(1) };
            out.push_str(if payload == 0 { "false" } else { "true" });
        }
        2 => {
            let payload = unsafe { *ptr.add(1) };
            out.push_str(&int_text(payload));
        }
        3 => {
            let payload = unsafe { *ptr.add(1) };
            write_json_string(text_ref(payload), out);
        }
        4 => {
            let payload = unsafe { *ptr.add(1) };
            let arr = array_ref(payload);
            out.push('[');
            for i in 0..arr.len as usize {
                if i > 0 {
                    out.push(',');
                }
                encode_json_value(unsafe { *arr.data.add(i) }, out);
            }
            out.push(']');
        }
        5 => {
            let payload = unsafe { *ptr.add(1) };
            let arr = array_ref(payload);
            if arr.len % 2 != 0 {
                fault("corrupt json object");
            }
            let mut pairs: Vec<(u64, u64)> = Vec::with_capacity((arr.len / 2) as usize);
            for pair in (0..arr.len as usize).step_by(2) {
                pairs.push((
                    unsafe { *arr.data.add(pair) },
                    unsafe { *arr.data.add(pair + 1) },
                ));
            }
            pairs.sort_by(|a, b| text_ref(a.0).cmp(text_ref(b.0)));
            out.push('{');
            for (index, (key, value)) in pairs.into_iter().enumerate() {
                if index > 0 {
                    out.push(',');
                }
                write_json_string(text_ref(key), out);
                out.push(':');
                encode_json_value(value, out);
            }
            out.push('}');
        }
        6 => {
            let payload = unsafe { *ptr.add(1) };
            let canonical = protocol_codec::normalize_json_decimal(text_ref(payload))
                .unwrap_or_else(|error| fault(&format!("invalid Json::Decimal payload: {error}")));
            out.push_str(&canonical);
        }
        _ => fault("invalid json tag"),
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_json_encode(value: u64) -> u64 {
    let mut out = String::new();
    encode_json_value(value, &mut out);
    make_text(out)
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_json_decimal(text: u64) -> u64 {
    match protocol_codec::normalize_json_decimal(text_ref(text)) {
        Ok(canonical) => make_tagged(0, json_leaf(6, make_text(canonical))),
        Err(message) => make_tagged(1, make_text(message)),
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_json_decimal_text(value: u64) -> u64 {
    if value == 0 {
        return make_tagged(1, make_text("invalid json value".into()));
    }
    let ptr = value as *const u64;
    let tag = unsafe { *ptr };
    if tag != 6 {
        return make_tagged(1, make_text("expected Json::Decimal".into()));
    }
    let payload = unsafe { *ptr.add(1) };
    match protocol_codec::normalize_json_decimal(text_ref(payload)) {
        Ok(canonical) => make_tagged(0, make_text(canonical)),
        Err(message) => make_tagged(1, make_text(message)),
    }
}

fn make_record(fields: Vec<u64>) -> u64 {
    let ptr = alloc_raw_words(fields.len());
    for (index, value) in fields.into_iter().enumerate() {
        unsafe {
            *ptr.add(index) = value;
        }
    }
    ptr as u64
}

fn record_fields(value: u64, count: usize) -> Vec<u64> {
    if value == 0 {
        fault("invalid record value");
    }
    let ptr = value as *const u64;
    (0..count).map(|index| unsafe { *ptr.add(index) }).collect()
}

fn map_pairs(map: u64) -> Vec<(String, String)> {
    let arr = array_ref(map);
    let len = arr.len as usize;
    if len % 2 != 0 {
        fault("corrupt map value");
    }
    let mut pairs = Vec::with_capacity(len / 2);
    for pair in (0..len).step_by(2) {
        let key = text_ref(unsafe { *arr.data.add(pair) }).to_string();
        let value = text_ref(unsafe { *arr.data.add(pair + 1) }).to_string();
        pairs.push((key, value));
    }
    pairs
}

fn make_map_from_pairs(pairs: &[(String, String)]) -> u64 {
    let mut values = Vec::with_capacity(pairs.len() * 2);
    for (key, value) in pairs {
        values.push(make_text(key.clone()));
        values.push(make_text(value.clone()));
    }
    make_array(values)
}

fn url_value(parts: protocol_codec::UrlParts) -> u64 {
    make_record(vec![
        make_text(parts.scheme),
        make_text(parts.host),
        encode_small(parts.port),
        make_text(parts.path),
        make_text(parts.query),
        make_text(parts.fragment),
    ])
}

fn url_from_record(value: u64) -> protocol_codec::UrlParts {
    let fields = record_fields(value, 6);
    protocol_codec::UrlParts {
        scheme: text_ref(fields[0]).to_string(),
        host: text_ref(fields[1]).to_string(),
        port: decode_index(fields[2]) as i64,
        path: text_ref(fields[3]).to_string(),
        query: text_ref(fields[4]).to_string(),
        fragment: text_ref(fields[5]).to_string(),
    }
}

fn http_request_value(parts: protocol_codec::HttpRequestParts) -> u64 {
    make_record(vec![
        make_text(parts.method),
        make_text(parts.path),
        make_text(parts.query),
        make_map_from_pairs(&parts.headers),
        make_bytes(parts.body),
    ])
}

fn http_response_value(parts: protocol_codec::HttpResponseParts) -> u64 {
    make_record(vec![
        encode_small(parts.status),
        make_map_from_pairs(&parts.headers),
        make_bytes(parts.body),
    ])
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_text_to_bytes(text: u64) -> u64 {
    make_bytes(text_ref(text).as_bytes().to_vec())
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_bytes_to_text(data: u64) -> u64 {
    match std::str::from_utf8(bytes_ref(data)) {
        Ok(text) => make_tagged(0, make_text(text.to_string())),
        Err(error) => make_tagged(
            1,
            make_text(format!(
                "invalid UTF-8 at byte {}",
                error.valid_up_to()
            )),
        ),
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_bytes_len(ptr: u64) -> u64 {
    encode_count(bytes_ref(ptr).len())
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_bytes_slice(ptr: u64, lo: u64, hi: u64) -> u64 {
    let lower = decode_index(lo);
    let upper = decode_index(hi);
    let data = bytes_ref(ptr);
    if lower > upper || upper > data.len() {
        fault("bytes slice out of bounds");
    }
    make_bytes(data[lower..upper].to_vec())
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_bytes_slice_unchecked(ptr: u64, lo: u64, hi: u64) -> u64 {
    let lower = decode_small(lo) as usize;
    let upper = decode_small(hi) as usize;
    let data = bytes_ref(ptr);
    make_bytes(data[lower..upper].to_vec())
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_bytes_concat(a: u64, b: u64) -> u64 {
    let mut out = bytes_ref(a).to_vec();
    out.extend_from_slice(bytes_ref(b));
    make_bytes(out)
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_bytes_eq(a: u64, b: u64) -> u64 {
    bool_value(bytes_ref(a) == bytes_ref(b))
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_bytes_ne(a: u64, b: u64) -> u64 {
    bool_value(bytes_ref(a) != bytes_ref(b))
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_bytes_to_hex(data: u64) -> u64 {
    make_text(protocol_codec::hex_encode(bytes_ref(data)))
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_bytes_from_hex(text: u64) -> u64 {
    match protocol_codec::hex_decode(text_ref(text)) {
        Ok(bytes) => make_tagged(0, make_bytes(bytes)),
        Err(message) => make_tagged(1, make_text(message)),
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_bytes_to_base64(data: u64) -> u64 {
    make_text(protocol_codec::base64_encode(bytes_ref(data)))
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_bytes_from_base64(text: u64) -> u64 {
    match protocol_codec::base64_decode(text_ref(text)) {
        Ok(bytes) => make_tagged(0, make_bytes(bytes)),
        Err(message) => make_tagged(1, make_text(message)),
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_percent_encode(text: u64) -> u64 {
    make_text(protocol_codec::percent_encode(text_ref(text)))
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_percent_decode(text: u64) -> u64 {
    match protocol_codec::percent_decode(text_ref(text)) {
        Ok(decoded) => make_tagged(0, make_text(decoded)),
        Err(message) => make_tagged(1, make_text(message)),
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_url_parse(text: u64) -> u64 {
    match protocol_codec::url_parse(text_ref(text)) {
        Ok(parts) => make_tagged(0, url_value(parts)),
        Err(message) => make_tagged(1, make_text(message)),
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_url_format(url: u64) -> u64 {
    make_text(protocol_codec::url_format(&url_from_record(url)))
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_url_parse_query(query: u64) -> u64 {
    match protocol_codec::query_parse(text_ref(query)) {
        Ok(pairs) => make_tagged(0, make_map_from_pairs(&pairs)),
        Err(message) => make_tagged(1, make_text(message)),
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_url_format_query(params: u64) -> u64 {
    let pairs = map_pairs(params);
    match protocol_codec::query_format(&pairs) {
        Ok(text) => make_tagged(0, make_text(text)),
        Err(message) => make_tagged(1, make_text(message)),
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_http_parse_request(wire: u64) -> u64 {
    match protocol_codec::http_parse_request(bytes_ref(wire)) {
        Ok(parts) => make_tagged(0, http_request_value(parts)),
        Err(message) => make_tagged(1, make_text(message)),
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_http_format_request(request: u64) -> u64 {
    let fields = record_fields(request, 5);
    let method = text_ref(fields[0]).to_string();
    let path = text_ref(fields[1]).to_string();
    let query = text_ref(fields[2]).to_string();
    let headers = map_pairs(fields[3]);
    let body = bytes_ref(fields[4]);
    match protocol_codec::http_format_request(&method, &path, &query, &headers, body) {
        Ok(wire) => make_tagged(0, make_bytes(wire)),
        Err(message) => make_tagged(1, make_text(message)),
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_http_parse_response(wire: u64) -> u64 {
    match protocol_codec::http_parse_response(bytes_ref(wire)) {
        Ok(parts) => make_tagged(0, http_response_value(parts)),
        Err(message) => make_tagged(1, make_text(message)),
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_http_format_response(response: u64) -> u64 {
    let fields = record_fields(response, 3);
    let status = decode_index(fields[0]) as i64;
    let headers = map_pairs(fields[1]);
    let body = bytes_ref(fields[2]);
    match protocol_codec::http_format_response(status, &headers, body) {
        Ok(wire) => make_tagged(0, make_bytes(wire)),
        Err(message) => make_tagged(1, make_text(message)),
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_http_header_get(headers: u64, name: u64) -> u64 {
    let pairs = map_pairs(headers);
    match protocol_codec::header_get(&pairs, text_ref(name)) {
        Some(value) => make_tagged(1, make_text(value)),
        None => make_tagged(0, 0),
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_http_header_put(headers: u64, name: u64, value: u64) -> u64 {
    let pairs = map_pairs(headers);
    let updated = protocol_codec::header_put_pairs(&pairs, text_ref(name), text_ref(value));
    make_map_from_pairs(&updated)
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_http_header_remove(headers: u64, name: u64) -> u64 {
    let pairs = map_pairs(headers);
    let updated = protocol_codec::header_remove_pairs(&pairs, text_ref(name));
    make_map_from_pairs(&updated)
}

struct AxiomDesc {
    kind: u8,
    a: u32,
    b: u32,
    lo: &'static str,
    hi: &'static str,
    fields: &'static [u32],
    field_names: &'static [&'static str],
    variants: &'static [&'static [u32]],
    variant_names: &'static [&'static str],
}

fn desc_of(id: u32) -> &'static AxiomDesc {
    AXIOM_DESCS
        .get(id as usize)
        .unwrap_or_else(|| fault("invalid type descriptor"))
}

fn desc_int_value(d: &AxiomDesc, text: &str) -> Result<Big, String> {
    let value = Big::parse(text).map_err(|error| format!("invalid Integer: {error}"))?;
    if !d.lo.is_empty() {
        let lo = Big::parse(d.lo).map_err(|error| format!("invalid lower bound: {error}"))?;
        if value.cmp(&lo) == Ordering::Less {
            return Err(format!("Integer {text} is below {}", d.lo));
        }
    }
    if !d.hi.is_empty() {
        let hi = Big::parse(d.hi).map_err(|error| format!("invalid upper bound: {error}"))?;
        if value.cmp(&hi) == Ordering::Greater {
            return Err(format!("Integer {text} is above {}", d.hi));
        }
    }
    Ok(value)
}

fn deep_copy(desc_id: u32, value: u64) -> u64 {
    let d = desc_of(desc_id);
    match d.kind {
        0 | 10 | 12 => value,
        1 => {
            if is_small(value) || value == 0 {
                value
            } else {
                encode_big(decode(value))
            }
        }
        2 => alloc_text_box(text_ref(value).to_string()),
        3 | 8 => {
            let arr = array_ref(value);
            let len = arr.len as usize;
            let mut values = Vec::with_capacity(len);
            for i in 0..len {
                let v = unsafe { *arr.data.add(i) };
                values.push(deep_copy(d.a, v));
            }
            alloc_array_values(values)
        }
        4 => {
            let src = value as *const u64;
            if value == 0 {
                fault("invalid record value");
            }
            let dst = alloc_raw_words(d.fields.len());
            for (i, &field_desc) in d.fields.iter().enumerate() {
                let v = unsafe { *src.add(i) };
                let copy = deep_copy(field_desc, v);
                unsafe {
                    *dst.add(i) = copy;
                }
            }
            dst as u64
        }
        5 => {
            if value == 0 {
                fault("invalid enum value");
            }
            let src = value as *const u64;
            let tag = unsafe { *src } as usize;
            let variant = d
                .variants
                .get(tag)
                .copied()
                .unwrap_or_else(|| fault("invalid enum tag"));
            let max_len = d.variants.iter().map(|v| v.len()).max().unwrap_or(0);
            let dst = alloc_raw_words(1 + max_len);
            unsafe {
                *dst = tag as u64;
            }
            for (i, &payload_desc) in variant.iter().enumerate() {
                let v = unsafe { *src.add(1 + i) };
                let copy = deep_copy(payload_desc, v);
                unsafe {
                    *dst.add(1 + i) = copy;
                }
            }
            dst as u64
        }
        6 => {
            if value == 0 {
                fault("invalid option value");
            }
            let src = value as *const u64;
            let tag = unsafe { *src };
            let dst = alloc_raw_words(2);
            unsafe {
                *dst = tag;
                *dst.add(1) = 0;
            }
            if tag == 1 {
                let v = unsafe { *src.add(1) };
                let copy = deep_copy(d.a, v);
                unsafe {
                    *dst.add(1) = copy;
                }
            }
            dst as u64
        }
        7 => {
            if value == 0 {
                fault("invalid result value");
            }
            let src = value as *const u64;
            let tag = unsafe { *src };
            let inner = if tag == 0 { d.a } else { d.b };
            let dst = alloc_raw_words(2);
            let v = unsafe { *src.add(1) };
            let copy = deep_copy(inner, v);
            unsafe {
                *dst = tag;
                *dst.add(1) = copy;
            }
            dst as u64
        }
        9 => {
            let arr = array_ref(value);
            if arr.len % 2 != 0 {
                fault("corrupt map value");
            }
            let mut values = Vec::with_capacity(arr.len as usize);
            for pair in (0..arr.len as usize).step_by(2) {
                let k = unsafe { *arr.data.add(pair) };
                let v = unsafe { *arr.data.add(pair + 1) };
                values.push(deep_copy(d.a, k));
                values.push(deep_copy(d.b, v));
            }
            alloc_array_values(values)
        }
        10 => alloc_bytes_box(bytes_ref(value).to_vec()),
        11 => {
            let arr = array_ref(value);
            let len = arr.len as usize;
            let mut values = Vec::with_capacity(len);
            for i in 0..len {
                let elem = unsafe { *arr.data.add(i) };
                values.push(deep_copy(d.a, elem));
            }
            alloc_array_values(values)
        }
        _ => fault("invalid type descriptor kind"),
    }
}

fn value_eq(desc_id: u32, a: u64, b: u64) -> bool {
    let d = desc_of(desc_id);
    match d.kind {
        0 => (a != 0) == (b != 0),
        1 => compare(a, b) == Ordering::Equal,
        2 => text_ref(a) == text_ref(b),
        10 => bytes_ref(a) == bytes_ref(b),
        12 => a == b,
        3 | 8 => {
            let left = array_ref(a);
            let right = array_ref(b);
            if left.len != right.len {
                return false;
            }
            for i in 0..left.len as usize {
                let lv = unsafe { *left.data.add(i) };
                let rv = unsafe { *right.data.add(i) };
                if !value_eq(d.a, lv, rv) {
                    return false;
                }
            }
            true
        }
        4 => {
            if a == 0 || b == 0 {
                fault("invalid record value");
            }
            for (i, &field_desc) in d.fields.iter().enumerate() {
                let lv = unsafe { *(a as *const u64).add(i) };
                let rv = unsafe { *(b as *const u64).add(i) };
                if !value_eq(field_desc, lv, rv) {
                    return false;
                }
            }
            true
        }
        5 => {
            if a == 0 || b == 0 {
                fault("invalid enum value");
            }
            let lt = unsafe { *(a as *const u64) };
            let rt = unsafe { *(b as *const u64) };
            if lt != rt {
                return false;
            }
            let variant = d
                .variants
                .get(lt as usize)
                .copied()
                .unwrap_or_else(|| fault("invalid enum tag"));
            for (i, &payload_desc) in variant.iter().enumerate() {
                let lv = unsafe { *(a as *const u64).add(1 + i) };
                let rv = unsafe { *(b as *const u64).add(1 + i) };
                if !value_eq(payload_desc, lv, rv) {
                    return false;
                }
            }
            true
        }
        6 => {
            if a == 0 || b == 0 {
                fault("invalid option value");
            }
            let lt = unsafe { *(a as *const u64) };
            let rt = unsafe { *(b as *const u64) };
            if lt != rt {
                return false;
            }
            if lt == 1 {
                let lv = unsafe { *(a as *const u64).add(1) };
                let rv = unsafe { *(b as *const u64).add(1) };
                value_eq(d.a, lv, rv)
            } else {
                true
            }
        }
        7 => {
            if a == 0 || b == 0 {
                fault("invalid result value");
            }
            let lt = unsafe { *(a as *const u64) };
            let rt = unsafe { *(b as *const u64) };
            if lt != rt {
                return false;
            }
            let inner = if lt == 0 { d.a } else { d.b };
            let lv = unsafe { *(a as *const u64).add(1) };
            let rv = unsafe { *(b as *const u64).add(1) };
            value_eq(inner, lv, rv)
        }
        9 | 11 => {
            let left = array_ref(a);
            let right = array_ref(b);
            if left.len % 2 != 0 || right.len % 2 != 0 {
                fault("corrupt map value");
            }
            if d.kind == 9 && left.len != right.len {
                return false;
            }
            let (left_len, right_len, stride, key_desc, value_desc) = if d.kind == 9 {
                (left.len as usize, right.len as usize, 2usize, d.a, d.b)
            } else {
                (left.len as usize, right.len as usize, 1usize, d.a, 0)
            };
            if d.kind == 11 && left_len != right_len {
                return false;
            }
            if d.kind == 9 {
                for i in (0..left_len).step_by(stride) {
                    let lk = unsafe { *left.data.add(i) };
                    let lv = unsafe { *left.data.add(i + 1) };
                    let mut found = false;
                    for j in (0..right_len).step_by(stride) {
                        let rk = unsafe { *right.data.add(j) };
                        if value_eq(key_desc, lk, rk) {
                            let rv = unsafe { *right.data.add(j + 1) };
                            if !value_eq(value_desc, lv, rv) {
                                return false;
                            }
                            found = true;
                            break;
                        }
                    }
                    if !found {
                        return false;
                    }
                }
                true
            } else {
                for i in 0..left_len {
                    let lk = unsafe { *left.data.add(i) };
                    let mut found = false;
                    for j in 0..right_len {
                        let rk = unsafe { *right.data.add(j) };
                        if value_eq(key_desc, lk, rk) {
                            found = true;
                            break;
                        }
                    }
                    if !found {
                        return false;
                    }
                }
                true
            }
        }
        _ => fault("invalid type descriptor kind"),
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_value_eq(desc_id: u64, a: u64, b: u64) -> u64 {
    bool_value(value_eq(desc_id as u32, a, b))
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_deep_copy(desc_id: u64, value: u64) -> u64 {
    deep_copy(desc_id as u32, value)
}

fn deep_eq(desc_id: u32, a: u64, b: u64) -> bool {
    let d = desc_of(desc_id);
    match d.kind {
        0 => (a != 0) == (b != 0),
        1 => compare(a, b) == Ordering::Equal,
        2 => text_ref(a) == text_ref(b),
        10 => bytes_ref(a) == bytes_ref(b),
        12 => a == b,
        3 | 8 => {
            let left = array_ref(a);
            let right = array_ref(b);
            if left.len != right.len {
                return false;
            }
            for i in 0..left.len as usize {
                let x = unsafe { *left.data.add(i) };
                let y = unsafe { *right.data.add(i) };
                if !deep_eq(d.a, x, y) {
                    return false;
                }
            }
            true
        }
        4 => {
            if a == 0 || b == 0 {
                fault("invalid record value");
            }
            let left = a as *const u64;
            let right = b as *const u64;
            for (i, &field) in d.fields.iter().enumerate() {
                let x = unsafe { *left.add(i) };
                let y = unsafe { *right.add(i) };
                if !deep_eq(field, x, y) {
                    return false;
                }
            }
            true
        }
        5 => {
            if a == 0 || b == 0 {
                fault("invalid enum value");
            }
            let left = a as *const u64;
            let right = b as *const u64;
            let left_tag = unsafe { *left } as usize;
            let right_tag = unsafe { *right } as usize;
            if left_tag != right_tag {
                return false;
            }
            let payload = d
                .variants
                .get(left_tag)
                .copied()
                .unwrap_or_else(|| fault("invalid enum tag"));
            for (i, &payload_desc) in payload.iter().enumerate() {
                let x = unsafe { *left.add(1 + i) };
                let y = unsafe { *right.add(1 + i) };
                if !deep_eq(payload_desc, x, y) {
                    return false;
                }
            }
            true
        }
        6 => {
            if a == 0 || b == 0 {
                fault("invalid option value");
            }
            let left = a as *const u64;
            let right = b as *const u64;
            let left_tag = unsafe { *left };
            let right_tag = unsafe { *right };
            if left_tag != right_tag {
                return false;
            }
            if left_tag == 1 {
                let x = unsafe { *left.add(1) };
                let y = unsafe { *right.add(1) };
                deep_eq(d.a, x, y)
            } else {
                true
            }
        }
        7 => {
            if a == 0 || b == 0 {
                fault("invalid result value");
            }
            let left = a as *const u64;
            let right = b as *const u64;
            let left_tag = unsafe { *left };
            let right_tag = unsafe { *right };
            if left_tag != right_tag {
                return false;
            }
            let payload_desc = if left_tag == 0 { d.a } else { d.b };
            let x = unsafe { *left.add(1) };
            let y = unsafe { *right.add(1) };
            deep_eq(payload_desc, x, y)
        }
        9 => {
            let left = array_ref(a);
            let right = array_ref(b);
            if left.len != right.len {
                return false;
            }
            if left.len % 2 != 0 || right.len % 2 != 0 {
                fault("corrupt map value");
            }
            let mut used = vec![false; (right.len / 2) as usize];
            for left_pair in (0..left.len as usize).step_by(2) {
                let key = unsafe { *left.data.add(left_pair) };
                let value = unsafe { *left.data.add(left_pair + 1) };
                let mut found = false;
                for right_pair in (0..right.len as usize).step_by(2) {
                    let entry = right_pair / 2;
                    if used[entry] {
                        continue;
                    }
                    let other_key = unsafe { *right.data.add(right_pair) };
                    let other_value = unsafe { *right.data.add(right_pair + 1) };
                    if deep_eq(d.a, key, other_key) && deep_eq(d.b, value, other_value) {
                        used[entry] = true;
                        found = true;
                        break;
                    }
                }
                if !found {
                    return false;
                }
            }
            true
        }
        11 => {
            let left = array_ref(a);
            let right = array_ref(b);
            if left.len != right.len {
                return false;
            }
            let mut used = vec![false; right.len as usize];
            for i in 0..left.len as usize {
                let item = unsafe { *left.data.add(i) };
                let mut found = false;
                for j in 0..right.len as usize {
                    if used[j] {
                        continue;
                    }
                    let other = unsafe { *right.data.add(j) };
                    if deep_eq(d.a, item, other) {
                        used[j] = true;
                        found = true;
                        break;
                    }
                }
                if !found {
                    return false;
                }
            }
            true
        }
        _ => fault("invalid type descriptor kind"),
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_deep_eq(desc_id: u64, a: u64, b: u64) -> u64 {
    bool_value(deep_eq(desc_id as u32, a, b))
}

fn deep_cmp(desc_id: u32, a: u64, b: u64) -> i64 {
    fn sign(ordering: Ordering) -> i64 {
        match ordering {
            Ordering::Less => -1,
            Ordering::Equal => 0,
            Ordering::Greater => 1,
        }
    }
    let d = desc_of(desc_id);
    match d.kind {
        0 => sign((a != 0).cmp(&(b != 0))),
        1 => sign(compare(a, b)),
        2 => sign(text_ref(a).cmp(text_ref(b))),
        12 => sign(a.cmp(&b)),
        3 | 8 => {
            let left = array_ref(a);
            let right = array_ref(b);
            let common = left.len.min(right.len) as usize;
            for i in 0..common {
                let x = unsafe { *left.data.add(i) };
                let y = unsafe { *right.data.add(i) };
                let c = deep_cmp(d.a, x, y);
                if c != 0 {
                    return c;
                }
            }
            sign(left.len.cmp(&right.len))
        }
        10 => sign(bytes_ref(a).cmp(bytes_ref(b))),
        11 => {
            let left = array_ref(a);
            let right = array_ref(b);
            let mut lv: Vec<u64> = (0..left.len as usize)
                .map(|i| unsafe { *left.data.add(i) })
                .collect();
            let mut rv: Vec<u64> = (0..right.len as usize)
                .map(|i| unsafe { *right.data.add(i) })
                .collect();
            lv.sort_by(|x, y| deep_cmp(d.a, *x, *y).cmp(&0));
            rv.sort_by(|x, y| deep_cmp(d.a, *x, *y).cmp(&0));
            let common = lv.len().min(rv.len());
            for i in 0..common {
                let c = deep_cmp(d.a, lv[i], rv[i]);
                if c != 0 {
                    return c;
                }
            }
            sign(lv.len().cmp(&rv.len()))
        }
        4 => {
            if a == 0 || b == 0 {
                fault("invalid record value");
            }
            let left = a as *const u64;
            let right = b as *const u64;
            for (i, &field) in d.fields.iter().enumerate() {
                let x = unsafe { *left.add(i) };
                let y = unsafe { *right.add(i) };
                let c = deep_cmp(field, x, y);
                if c != 0 {
                    return c;
                }
            }
            0
        }
        5 => {
            if a == 0 || b == 0 {
                fault("invalid enum value");
            }
            let left = a as *const u64;
            let right = b as *const u64;
            let left_tag = unsafe { *left };
            let right_tag = unsafe { *right };
            if left_tag != right_tag {
                return if left_tag < right_tag { -1 } else { 1 };
            }
            let payload = d
                .variants
                .get(left_tag as usize)
                .copied()
                .unwrap_or_else(|| fault("invalid enum tag"));
            for (i, &payload_desc) in payload.iter().enumerate() {
                let x = unsafe { *left.add(1 + i) };
                let y = unsafe { *right.add(1 + i) };
                let c = deep_cmp(payload_desc, x, y);
                if c != 0 {
                    return c;
                }
            }
            0
        }
        6 => {
            if a == 0 || b == 0 {
                fault("invalid option value");
            }
            let left = a as *const u64;
            let right = b as *const u64;
            let left_tag = unsafe { *left };
            let right_tag = unsafe { *right };
            if left_tag != right_tag {
                return if left_tag < right_tag { -1 } else { 1 };
            }
            if left_tag == 1 {
                let x = unsafe { *left.add(1) };
                let y = unsafe { *right.add(1) };
                deep_cmp(d.a, x, y)
            } else {
                0
            }
        }
        7 => {
            if a == 0 || b == 0 {
                fault("invalid result value");
            }
            let left = a as *const u64;
            let right = b as *const u64;
            let left_tag = unsafe { *left };
            let right_tag = unsafe { *right };
            if left_tag != right_tag {
                return if left_tag < right_tag { -1 } else { 1 };
            }
            let payload_desc = if left_tag == 0 { d.a } else { d.b };
            let x = unsafe { *left.add(1) };
            let y = unsafe { *right.add(1) };
            deep_cmp(payload_desc, x, y)
        }
        9 => {
            let left = array_ref(a);
            let right = array_ref(b);
            if left.len % 2 != 0 || right.len % 2 != 0 {
                fault("corrupt map value");
            }
            let entries_of = |arr: &AxiomArray| {
                let mut entries = Vec::with_capacity((arr.len / 2) as usize);
                for pair in (0..arr.len as usize).step_by(2) {
                    let key = unsafe { *arr.data.add(pair) };
                    let value = unsafe { *arr.data.add(pair + 1) };
                    entries.push((key, value));
                }
                entries.sort_by(|x, y| {
                    let c = deep_cmp(d.a, x.0, y.0);
                    if c != 0 {
                        return c.cmp(&0);
                    }
                    deep_cmp(d.b, x.1, y.1).cmp(&0)
                });
                entries
            };
            let left_entries = entries_of(left);
            let right_entries = entries_of(right);
            let common = left_entries.len().min(right_entries.len());
            for i in 0..common {
                let key_cmp = deep_cmp(d.a, left_entries[i].0, right_entries[i].0);
                if key_cmp != 0 {
                    return key_cmp;
                }
                let value_cmp = deep_cmp(d.b, left_entries[i].1, right_entries[i].1);
                if value_cmp != 0 {
                    return value_cmp;
                }
            }
            sign(left_entries.len().cmp(&right_entries.len()))
        }
        _ => fault("invalid type descriptor kind"),
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_deep_cmp(desc_id: u64, a: u64, b: u64) -> i64 {
    deep_cmp(desc_id as u32, a, b)
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_array_relocate(ptr: u64, elem_desc: u64) -> u64 {
    let arr = array_ref(ptr);
    let len = arr.len as usize;
    for i in 0..len {
        let old = unsafe { *arr.data.add(i) };
        let copy = deep_copy(elem_desc as u32, old);
        unsafe {
            *arr.data.add(i) = copy;
        }
    }
    0
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_loop_enter() -> u64 {
    with_arena(|m| {
        let parent = m.target();
        let a = m.arenas.len();
        m.arenas.push(Arena::default());
        let b = m.arenas.len();
        m.arenas.push(Arena::default());
        m.frames.push(LoopFrame {
            a,
            b,
            active: a,
            parent,
        });
    });
    0
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_loop_iter_begin() -> u64 {
    with_arena(|m| {
        let frame = m.frames.last().copied().unwrap_or_else(|| fault("loop stack underflow"));
        let next = if frame.active == frame.a {
            frame.b
        } else {
            frame.a
        };
        m.arenas[next].clear();
        m.resets += 1;
        if let Some(frame) = m.frames.last_mut() {
            frame.active = next;
        }
    });
    0
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_loop_iter_commit() -> u64 {
    with_arena(|m| {
        let frame = m.frames.last().copied().unwrap_or_else(|| fault("loop stack underflow"));
        let old = if frame.active == frame.a {
            frame.b
        } else {
            frame.a
        };
        m.clear_arena(old);
    });
    0
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_loop_exit_begin() -> u64 {
    with_arena(|m| {
        let parent = m
            .frames
            .last()
            .map(|f| f.parent)
            .unwrap_or_else(|| fault("loop stack underflow"));
        m.override_target = Some(parent);
    });
    0
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_loop_exit_commit() -> u64 {
    with_arena(|m| {
        let frame = m.frames.pop().unwrap_or_else(|| fault("loop stack underflow"));
        m.override_target = None;
        m.clear_arena(frame.a);
        m.clear_arena(frame.b);
        m.arenas.truncate(frame.a);
    });
    0
}
#[unsafe(no_mangle)]
pub extern "C" fn axiom_return_escape(desc_id: u64, value: u64, depth: u64) -> u64 {
    let depth = depth as usize;
    if depth == 0 {
        return value;
    }
    let parent = with_arena(|m| {
        if depth > m.frames.len() {
            fault("loop stack underflow");
        }
        let parent = m.frames[m.frames.len() - depth].parent;
        m.override_target = Some(parent);
        parent
    });
    let _ = parent;
    let copy = if desc_id == u64::MAX {
        value
    } else {
        deep_copy(desc_id as u32, value)
    };
    with_arena(|m| {
        m.override_target = None;
        let mut truncate_to = m.arenas.len();
        for _ in 0..depth {
            let frame = m.frames.pop().unwrap_or_else(|| fault("loop stack underflow"));
            m.clear_arena(frame.a);
            m.clear_arena(frame.b);
            truncate_to = truncate_to.min(frame.a);
        }
        m.arenas.truncate(truncate_to);
    });
    copy
}

fn print_arena_stats() {
    if std::env::var_os("AXIOM_ARENA_STATS").is_some() {
        with_arena(|m| {
            let live: usize = m.arenas.iter().map(Arena::live).sum();
            eprintln!(
                "arena: allocations={} resets={} peak_live={} live={} global_live={} global_peak_live={}",
                m.allocations,
                m.resets,
                m.peak_live,
                live,
                GLOBAL_ARENA_LIVE.load(std::sync::atomic::Ordering::SeqCst),
                GLOBAL_ARENA_PEAK.load(std::sync::atomic::Ordering::SeqCst)
            );
        });
    }
    if std::env::var_os("AXIOM_TASK_STATS").is_some() {
        use std::sync::atomic::Ordering as O;
        let created = TASK_CREATED.load(O::SeqCst);
        let finished = TASK_FINISHED.load(O::SeqCst);
        eprintln!(
            "tasks: created={} finished={} live={} peak_live={}",
            created,
            finished,
            created.saturating_sub(TASK_EVICTED.load(O::SeqCst)),
            TASK_PEAK.load(O::SeqCst)
        );
    }
}

fn parse_array_int(text: &str, min: &str, max: &str) -> Result<u64, (i32, String)> {
    let inner = text
        .strip_prefix('[')
        .and_then(|s| s.strip_suffix(']'))
        .ok_or_else(|| (2, format!("array must look like [a,b,...], got {text}")))?;
    let lower = if min.is_empty() {
        None
    } else {
        Some(Big::parse(min).map_err(|e| (2, format!("invalid array bound {min}: {e}")))?)
    };
    let upper = if max.is_empty() {
        None
    } else {
        Some(Big::parse(max).map_err(|e| (2, format!("invalid array bound {max}: {e}")))?)
    };
    let mut values = vec![];
    if !inner.is_empty() {
        for part in inner.split(',') {
            let value = Big::parse(part)
                .map_err(|e| (2, format!("invalid integer {part:?} in array: {e}")))?;
            if let Some(lower) = &lower
                && value.cmp(lower) == Ordering::Less
            {
                return Err((2, format!("array element {part} is below {min}")));
            }
            if let Some(upper) = &upper
                && value.cmp(upper) == Ordering::Greater
            {
                return Err((2, format!("array element {part} is above {max}")));
            }
            values.push(encode_big(value));
        }
    }
    Ok(make_array(values))
}
fn parse_array_bool(text: &str) -> Result<u64, (i32, String)> {
    let inner = text
        .strip_prefix('[')
        .and_then(|s| s.strip_suffix(']'))
        .ok_or_else(|| (2, format!("array must look like [true,false], got {text}")))?;
    let mut values = vec![];
    if !inner.is_empty() {
        for part in inner.split(',') {
            match part {
                "true" => values.push(1u64),
                "false" => values.push(0u64),
                _ => return Err((2, format!("expected true or false in array, got {part}"))),
            }
        }
    }
    Ok(make_array(values))
}

#[derive(Clone, Debug)]
enum JVal {
    Null,
    Bool(bool),
    Num(String),
    Str(String),
    Arr(Vec<JVal>),
    Obj(Vec<(String, JVal)>),
}

struct JParser {
    chars: Vec<char>,
    pos: usize,
}

impl JParser {
    fn new(text: &str) -> Self {
        Self {
            chars: text.chars().collect(),
            pos: 0,
        }
    }
    fn peek(&self) -> Option<char> {
        self.chars.get(self.pos).copied()
    }
    fn bump(&mut self) -> Option<char> {
        let ch = self.peek();
        if ch.is_some() {
            self.pos += 1;
        }
        ch
    }
    fn skip_ws(&mut self) {
        while matches!(self.peek(), Some(' ' | '\n' | '\r' | '\t')) {
            self.pos += 1;
        }
    }
    fn parse(mut self) -> Result<JVal, String> {
        self.skip_ws();
        let value = self.value()?;
        self.skip_ws();
        if self.pos != self.chars.len() {
            return Err("trailing characters after JSON value".into());
        }
        Ok(value)
    }
    fn value(&mut self) -> Result<JVal, String> {
        self.skip_ws();
        match self.peek() {
            Some('n') => {
                self.keyword("null")?;
                Ok(JVal::Null)
            }
            Some('t') => {
                self.keyword("true")?;
                Ok(JVal::Bool(true))
            }
            Some('f') => {
                self.keyword("false")?;
                Ok(JVal::Bool(false))
            }
            Some('"') => Ok(JVal::Str(self.string()?)),
            Some('[') => {
                self.pos += 1;
                let mut items = vec![];
                self.skip_ws();
                if self.peek() == Some(']') {
                    self.pos += 1;
                    return Ok(JVal::Arr(items));
                }
                loop {
                    items.push(self.value()?);
                    self.skip_ws();
                    match self.bump() {
                        Some(',') => continue,
                        Some(']') => break,
                        _ => return Err("expected ',' or ']' in array".into()),
                    }
                }
                Ok(JVal::Arr(items))
            }
            Some('{') => {
                self.pos += 1;
                let mut fields = vec![];
                self.skip_ws();
                if self.peek() == Some('}') {
                    self.pos += 1;
                    return Ok(JVal::Obj(fields));
                }
                loop {
                    self.skip_ws();
                    let key = self.string()?;
                    self.skip_ws();
                    if self.bump() != Some(':') {
                        return Err("expected ':' in object".into());
                    }
                    let value = self.value()?;
                    fields.push((key, value));
                    self.skip_ws();
                    match self.bump() {
                        Some(',') => continue,
                        Some('}') => break,
                        _ => return Err("expected ',' or '}' in object".into()),
                    }
                }
                Ok(JVal::Obj(fields))
            }
            Some('-' | '0'..='9') => {
                let mut text = String::new();
                if self.peek() == Some('-') {
                    text.push(self.bump().unwrap_or('-'));
                }
                while let Some(ch) = self.peek() {
                    if ch.is_ascii_digit() {
                        text.push(ch);
                        self.pos += 1;
                    } else if matches!(ch, '.' | 'e' | 'E' | '+' | '-') {
                        return Err("only integer JSON numbers are supported".into());
                    } else {
                        break;
                    }
                }
                if text.is_empty() || text == "-" {
                    return Err("invalid JSON number".into());
                }
                Ok(JVal::Num(text))
            }
            _ => Err(format!("unexpected JSON token at {}", self.pos)),
        }
    }
    fn keyword(&mut self, word: &str) -> Result<(), String> {
        for expected in word.chars() {
            if self.bump() != Some(expected) {
                return Err(format!("expected {word}"));
            }
        }
        Ok(())
    }
    fn string(&mut self) -> Result<String, String> {
        if self.bump() != Some('"') {
            return Err("expected string".into());
        }
        let mut out = String::new();
        loop {
            let ch = self.bump().ok_or("unterminated string")?;
            match ch {
                '"' => return Ok(out),
                '\\' => {
                    let esc = self.bump().ok_or("unterminated escape")?;
                    match esc {
                        '"' => out.push('"'),
                        '\\' => out.push('\\'),
                        '/' => out.push('/'),
                        'b' => out.push('\u{8}'),
                        'f' => out.push('\u{c}'),
                        'n' => out.push('\n'),
                        'r' => out.push('\r'),
                        't' => out.push('\t'),
                        'u' => {
                            let mut code = 0u32;
                            for _ in 0..4 {
                                let digit = self.bump().ok_or("short unicode escape")?;
                                let value = digit.to_digit(16).ok_or("bad unicode escape")?;
                                code = code * 16 + value;
                            }
                            let ch = char::from_u32(code).ok_or("invalid unicode scalar")?;
                            out.push(ch);
                        }
                        _ => return Err("unknown JSON escape".into()),
                    }
                }
                ch => out.push(ch),
            }
        }
    }
}

fn json_escape(text: &str) -> String {
    let mut out = String::new();
    for ch in text.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{8}' => out.push_str("\\b"),
            '\u{c}' => out.push_str("\\f"),
            ch if (ch as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", ch as u32)),
            ch => out.push(ch),
        }
    }
    out
}

fn json_stringify(value: &JVal) -> String {
    match value {
        JVal::Null => "null".into(),
        JVal::Bool(true) => "true".into(),
        JVal::Bool(false) => "false".into(),
        JVal::Num(text) => text.clone(),
        JVal::Str(text) => format!("\"{}\"", json_escape(text)),
        JVal::Arr(items) => {
            let inner = items
                .iter()
                .map(json_stringify)
                .collect::<Vec<_>>()
                .join(",");
            format!("[{inner}]")
        }
        JVal::Obj(fields) => {
            let inner = fields
                .iter()
                .map(|(key, value)| format!("\"{}\":{}", json_escape(key), json_stringify(value)))
                .collect::<Vec<_>>()
                .join(",");
            format!("{{{inner}}}")
        }
    }
}

fn value_to_json(desc_id: u32, value: u64) -> JVal {
    let d = desc_of(desc_id);
    match d.kind {
        0 => JVal::Bool(value != 0),
        1 => JVal::Num(int_text(value)),
        2 => JVal::Str(text_ref(value).to_string()),
        10 => JVal::Str(protocol_codec::base64_encode(bytes_ref(value))),
        12 => JVal::Num(int_text(value)),
        3 | 8 => {
            let arr = array_ref(value);
            let mut items = Vec::with_capacity(arr.len as usize);
            for i in 0..arr.len as usize {
                let elem = unsafe { *arr.data.add(i) };
                items.push(value_to_json(d.a, elem));
            }
            JVal::Arr(items)
        }
        9 => {
            let arr = array_ref(value);
            let len = arr.len as usize;
            if len % 2 != 0 {
                fault("corrupt map value");
            }
            let mut items = Vec::with_capacity(len / 2);
            for pair in (0..len).step_by(2) {
                let key = unsafe { *arr.data.add(pair) };
                let val = unsafe { *arr.data.add(pair + 1) };
                items.push(JVal::Arr(vec![value_to_json(d.a, key), value_to_json(d.b, val)]));
            }
            JVal::Arr(items)
        }
        11 => {
            let arr = array_ref(value);
            let len = arr.len as usize;
            let mut items = Vec::with_capacity(len);
            for i in 0..len {
                let elem = unsafe { *arr.data.add(i) };
                items.push(value_to_json(d.a, elem));
            }
            JVal::Arr(items)
        }
        4 => {
            if value == 0 {
                fault("invalid record value");
            }
            let src = value as *const u64;
            let mut fields = Vec::with_capacity(d.fields.len());
            for (i, &field_desc) in d.fields.iter().enumerate() {
                let name = d
                    .field_names
                    .get(i)
                    .copied()
                    .unwrap_or_else(|| fault("missing record field name"));
                let field_value = unsafe { *src.add(i) };
                fields.push((name.to_string(), value_to_json(field_desc, field_value)));
            }
            JVal::Obj(fields)
        }
        5 => {
            if value == 0 {
                fault("invalid enum value");
            }
            let src = value as *const u64;
            let tag = unsafe { *src } as usize;
            let variant = d
                .variants
                .get(tag)
                .copied()
                .unwrap_or_else(|| fault("invalid enum tag"));
            let name = d
                .variant_names
                .get(tag)
                .copied()
                .unwrap_or_else(|| fault("missing enum variant name"));
            let mut payload = Vec::with_capacity(variant.len());
            for (i, &payload_desc) in variant.iter().enumerate() {
                let item = unsafe { *src.add(1 + i) };
                payload.push(value_to_json(payload_desc, item));
            }
            JVal::Obj(vec![(name.to_string(), JVal::Arr(payload))])
        }
        6 => {
            if value == 0 {
                fault("invalid option value");
            }
            let src = value as *const u64;
            let tag = unsafe { *src };
            if tag == 0 {
                JVal::Null
            } else {
                value_to_json(d.a, unsafe { *src.add(1) })
            }
        }
        7 => {
            if value == 0 {
                fault("invalid result value");
            }
            let src = value as *const u64;
            let tag = unsafe { *src };
            let (key, inner) = if tag == 0 {
                ("Ok", d.a)
            } else {
                ("Err", d.b)
            };
            JVal::Obj(vec![(
                key.to_string(),
                value_to_json(inner, unsafe { *src.add(1) }),
            )])
        }
        _ => fault("invalid type descriptor kind"),
    }
}

fn json_to_value(desc_id: u32, value: &JVal) -> u64 {
    let d = desc_of(desc_id);
    match d.kind {
        0 => match value {
            JVal::Bool(true) => 1,
            JVal::Bool(false) => 0,
            _ => fault("external effect expected Bool"),
        },
        1 => match value {
            JVal::Num(text) | JVal::Str(text) => {
                let parsed = desc_int_value(d, text)
                    .unwrap_or_else(|error| fault(&format!("invalid integer from effect: {error}")));
                encode_big(parsed)
            }
            _ => fault("external effect expected Integer"),
        },
        2 => match value {
            JVal::Str(text) => make_text(text.clone()),
            _ => fault("external effect expected Text"),
        },
        10 => match value {
            JVal::Str(text) => match protocol_codec::base64_decode(text) {
                Ok(bytes) => make_bytes(bytes),
                Err(error) => fault(&format!("external effect returned invalid base64 Bytes: {error}")),
            },
            _ => fault("external effect expected base64 string for Bytes"),
        },
        12 => fault("external effect cannot return Task or Channel"),
        3 | 8 => match value {
            JVal::Arr(items) => {
                let mut values = Vec::with_capacity(items.len());
                for item in items {
                    values.push(json_to_value(d.a, item));
                }
                alloc_array_values(values)
            }
            _ => fault("external effect expected Array"),
        },
        9 => match value {
            JVal::Arr(pairs) => {
                let mut values = Vec::with_capacity(pairs.len() * 2);
                for pair in pairs {
                    let JVal::Arr(kv) = pair else {
                        fault("external effect Map entry must be a [key, value] pair");
                    };
                    if kv.len() != 2 {
                        fault("external effect Map entry must be a [key, value] pair");
                    }
                    values.push(json_to_value(d.a, &kv[0]));
                    values.push(json_to_value(d.b, &kv[1]));
                }
                alloc_array_values(values)
            }
            _ => fault("external effect expected Map array"),
        },
        11 => match value {
            JVal::Arr(items) => {
                let mut values = Vec::with_capacity(items.len());
                for item in items {
                    values.push(json_to_value(d.a, item));
                }
                alloc_array_values(values)
            }
            _ => fault("external effect expected Set array"),
        },
        4 => match value {
            JVal::Obj(fields) => {
                let dst = alloc_raw_words(d.fields.len());
                for (i, (&field_desc, name)) in
                    d.fields.iter().zip(d.field_names.iter()).enumerate()
                {
                    let field = fields
                        .iter()
                        .find(|(key, _)| key.as_str() == *name)
                        .map(|(_, value)| value)
                        .unwrap_or_else(|| fault("external effect record is missing a field"));
                    let decoded = json_to_value(field_desc, field);
                    unsafe {
                        *dst.add(i) = decoded;
                    }
                }
                dst as u64
            }
            _ => fault("external effect expected Record object"),
        },
        5 => match value {
            JVal::Obj(fields) if fields.len() == 1 => {
                let (variant_name, payload) = &fields[0];
                let tag = d
                    .variant_names
                    .iter()
                    .position(|name| *name == variant_name.as_str())
                    .unwrap_or_else(|| fault("external effect returned unknown enum variant"));
                let variant = d.variants.get(tag).copied().unwrap_or_else(|| fault("bad variant"));
                let JVal::Arr(items) = payload else {
                    fault("external effect enum payload must be an array");
                };
                if items.len() != variant.len() {
                    fault("external effect enum payload arity mismatch");
                }
                let max_len = d.variants.iter().map(|v| v.len()).max().unwrap_or(0);
                let dst = alloc_raw_words(1 + max_len);
                unsafe {
                    *dst = tag as u64;
                }
                for (i, (&payload_desc, item)) in variant.iter().zip(items.iter()).enumerate() {
                    let decoded = json_to_value(payload_desc, item);
                    unsafe {
                        *dst.add(1 + i) = decoded;
                    }
                }
                dst as u64
            }
            _ => fault("external effect expected Enum object"),
        },
        6 => match value {
            JVal::Null => make_tagged(0, 0),
            other => make_tagged(1, json_to_value(d.a, other)),
        },
        7 => match value {
            JVal::Obj(fields) if fields.len() == 1 => {
                let (key, payload) = &fields[0];
                match key.as_str() {
                    "Ok" => make_tagged(0, json_to_value(d.a, payload)),
                    "Err" => make_tagged(1, json_to_value(d.b, payload)),
                    _ => fault("external effect Result must contain Ok or Err"),
                }
            }
            _ => fault("external effect expected Result object"),
        },
        _ => fault("invalid type descriptor kind"),
    }
}

#[unsafe(no_mangle)]
#[allow(clippy::too_many_arguments)]
pub extern "C" fn axiom_ext_call(
    op: u64,
    count: u64,
    d0: u64,
    v0: u64,
    d1: u64,
    v1: u64,
    d2: u64,
    v2: u64,
    d3: u64,
    v3: u64,
    d4: u64,
    v4: u64,
    d5: u64,
    v5: u64,
    d6: u64,
    v6: u64,
    d7: u64,
    v7: u64,
    res_desc: u64,
) -> u64 {
    let n = count as usize;
    if n > 8 {
        fault("too many external effect arguments");
    }
    let pairs = [(d0, v0), (d1, v1), (d2, v2), (d3, v3), (d4, v4), (d5, v5), (d6, v6), (d7, v7)];
    let mut args = Vec::with_capacity(n);
    for &(desc, val) in pairs.iter().take(n) {
        args.push(value_to_json(desc as u32, val));
    }
    let op_name = text_ref(op).to_string();
    let request = JVal::Obj(vec![
        ("op".into(), JVal::Str(op_name.clone())),
        ("args".into(), JVal::Arr(args)),
    ]);
    let mut line = json_stringify(&request);
    line.push('\n');
    let host = std::env::var("AXIOM_EFFECT_HOST")
        .unwrap_or_else(|_| fault("AXIOM_EFFECT_HOST is not configured"));
    let mut stream = std::net::TcpStream::connect(&host)
        .unwrap_or_else(|error| fault(&format!("external effect host {host} unavailable: {error}")));
    stream
        .write_all(line.as_bytes())
        .and_then(|_| stream.flush())
        .unwrap_or_else(|error| fault(&format!("external effect send failed: {error}")));
    let mut reader = std::io::BufReader::new(stream);
    let mut response = String::new();
    reader
        .read_line(&mut response)
        .unwrap_or_else(|error| fault(&format!("external effect receive failed: {error}")));
    if response.is_empty() {
        fault("external effect host closed connection");
    }
    let parsed = JParser::new(&response)
        .parse()
        .unwrap_or_else(|error| fault(&format!("invalid external effect response: {error}")));
    let JVal::Obj(fields) = parsed else {
        fault("external effect response must be an object");
    };
    if let Some(error_value) = fields.iter().find(|(key, _)| key == "error").map(|(_, value)| value) {
        let message = match error_value {
            JVal::Str(text) => text.clone(),
            other => json_stringify(other),
        };
        fault(&format!("external effect {op_name} failed: {message}"));
    }
    let ok = fields
        .iter()
        .find(|(key, _)| key == "ok")
        .map(|(_, value)| value)
        .unwrap_or_else(|| fault("external effect response has no ok field"));
    if res_desc == 0 {
        return 0;
    }
    json_to_value(res_desc as u32, ok)
}


// ---- Cooperative task runtime (slice 6c) ----
unsafe impl Send for Arena {}

fn run_rt() -> std::sync::MutexGuard<'static, RtState> {
    static RT: std::sync::OnceLock<std::sync::Mutex<RtState>> = std::sync::OnceLock::new();
    RT.get_or_init(|| {
        std::sync::Mutex::new(RtState {
            next_task: 1,
            next_channel: 1,
            current: 0,
            tasks: std::collections::BTreeMap::new(),
            channels: std::collections::BTreeMap::new(),
            ready: std::collections::VecDeque::new(),
            in_ready: std::collections::BTreeSet::new(),
            timers: Vec::new(),
        })
    })
    .lock()
    .unwrap_or_else(|e| e.into_inner())
}

struct AwaitWake {
    generation: std::sync::Mutex<u64>,
    cv: std::sync::Condvar,
}

impl AwaitWake {
    fn new() -> std::sync::Arc<Self> {
        std::sync::Arc::new(Self {
            generation: std::sync::Mutex::new(0),
            cv: std::sync::Condvar::new(),
        })
    }
    fn notify(&self) {
        let mut g = self
            .generation
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        *g = g.wrapping_add(1);
        self.cv.notify_one();
    }
    fn seen(&self) -> u64 {
        *self
            .generation
            .lock()
            .unwrap_or_else(|e| e.into_inner())
    }
    fn wait_after(&self, seen: u64) {
        let mut g = self
            .generation
            .lock()
            .unwrap_or_else(|e| e.into_inner());
        while *g == seen {
            g = self.cv.wait(g).unwrap_or_else(|e| e.into_inner());
        }
    }
}

struct Message {
    desc: u32,
    value: u64,
    arenas: Vec<Arena>,
}

struct ChannelState {
    desc: u32,
    queue: std::collections::VecDeque<Message>,
    closed: bool,
    waiters: Vec<u64>,
}

struct TaskEntry {
    parent: Option<u64>,
    wake: std::sync::Arc<AwaitWake>,
    done: bool,
    cancelled: bool,
    result_cancelled: bool,
    result_desc: u32,
    result: u64,
    owned_arenas: Vec<Arena>,
    waiters: Vec<u64>,
    scopes: Vec<Vec<u64>>,
    children: std::collections::BTreeSet<u64>,
    thread: Option<std::thread::JoinHandle<()>>,
}

struct RtState {
    next_task: u64,
    next_channel: u64,
    current: u64,
    tasks: std::collections::BTreeMap<u64, TaskEntry>,
    channels: std::collections::BTreeMap<u64, ChannelState>,
    ready: std::collections::VecDeque<u64>,
    in_ready: std::collections::BTreeSet<u64>,
    timers: Vec<(Instant, u64)>,
}

thread_local! {
    static TASK_ID: Cell<u64> = const { Cell::new(0) };
    static TASK_WAKE: RefCell<Option<std::sync::Arc<AwaitWake>>> = const { RefCell::new(None) };
}

static TASK_CREATED: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
static TASK_FINISHED: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
static TASK_EVICTED: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
static TASK_PEAK: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

fn task_created_note() {
    use std::sync::atomic::Ordering as O;
    let created = TASK_CREATED.fetch_add(1, O::SeqCst) + 1;
    let evicted = TASK_EVICTED.load(O::SeqCst);
    let live = created.saturating_sub(evicted);
    let mut peak = TASK_PEAK.load(O::SeqCst);
    while live > peak {
        match TASK_PEAK.compare_exchange_weak(peak, live, O::SeqCst, O::SeqCst) {
            Ok(_) => break,
            Err(now) => peak = now,
        }
    }
}
fn task_finished_note() {
    TASK_FINISHED.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
}
fn task_evicted_note() {
    TASK_EVICTED.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
}

fn current_task_id() -> u64 {
    let existing = TASK_ID.with(|c| c.get());
    if existing != 0 {
        return existing;
    }
    let wake = AwaitWake::new();
    let mut rt = run_rt();
    if rt.current == 0 {
        rt.tasks.insert(
            1,
            TaskEntry {
                parent: None,
                wake: wake.clone(),
                done: false,
                cancelled: false,
                result_cancelled: false,
                result_desc: u32::MAX,
                result: 0,
                owned_arenas: Vec::new(),
                waiters: Vec::new(),
                scopes: vec![Vec::new()],
                children: std::collections::BTreeSet::new(),
                thread: None,
            },
        );
        rt.next_task = 2;
        rt.current = 1;
    }
    drop(rt);
    TASK_ID.with(|c| c.set(1));
    TASK_WAKE.with(|w| *w.borrow_mut() = Some(wake));
    1
}

fn current_wake() -> std::sync::Arc<AwaitWake> {
    current_task_id();
    TASK_WAKE.with(|w| w.borrow().clone().expect("task wake"))
}

fn ready_push(rt: &mut RtState, id: u64) {
    let Some(t) = rt.tasks.get(&id) else {
        return;
    };
    if t.done {
        return;
    }
    if rt.in_ready.insert(id) {
        rt.ready.push_back(id);
    }
}

fn ready_pop(rt: &mut RtState) -> Option<u64> {
    while let Some(id) = rt.ready.pop_front() {
        rt.in_ready.remove(&id);
        if rt.tasks.get(&id).is_some_and(|t| !t.done) {
            return Some(id);
        }
    }
    None
}

fn wake_due_timers(rt: &mut RtState) {
    let now = Instant::now();
    let mut due = Vec::new();
    let mut keep = Vec::new();
    for (dl, id) in rt.timers.drain(..) {
        if dl <= now {
            due.push((dl, id));
        } else {
            keep.push((dl, id));
        }
    }
    rt.timers = keep;
    due.sort();
    for (_, id) in due {
        ready_push(rt, id);
    }
}

fn block_current() {
    let me = current_task_id();
    let wake = current_wake();
    let mut rt = run_rt();
    let seen = wake.seen();
    loop {
        wake_due_timers(&mut rt);
        if let Some(next) = ready_pop(&mut rt) {
            rt.current = next;
            if next == me {
                drop(rt);
                return;
            }
            let next_wake = rt.tasks.get(&next).map(|t| t.wake.clone());
            if let Some(nw) = next_wake {
                nw.notify();
            }
            drop(rt);
            wake.wait_after(seen);
            return;
        }
        if let Some((dl, _)) = rt.timers.iter().min().copied() {
            let now = Instant::now();
            if dl > now {
                let wait = dl - now;
                drop(rt);
                std::thread::sleep(wait);
                rt = run_rt();
                continue;
            }
        }
        drop(rt);
        fault("deadlock: all tasks are blocked");
    }
}

fn detached_copy(desc: u32, value: u64) -> (Arena, u64) {
    let outer = ARENA.with(|cell| {
        std::mem::replace(&mut *cell.borrow_mut(), ArenaManager::new())
    });
    let copied = deep_copy(desc, value);
    let arena = ARENA.with(|cell| {
        let mut slot = cell.borrow_mut();
        let mut inner = std::mem::replace(&mut *slot, outer);
        let mut first = Arena::default();
        if !inner.arenas.is_empty() {
            std::mem::swap(&mut first, &mut inner.arenas[0]);
        }
        first
    });
    (arena, copied)
}

fn take_current_arenas() -> Vec<Arena> {
    ARENA.with(|cell| {
        let mut m = cell.borrow_mut();
        let old = std::mem::replace(&mut m.arenas, vec![Arena::default()]);
        m.frames.clear();
        m.override_target = None;
        old
    })
}

fn wait_for_turn(id: u64, wake: &AwaitWake) {
    let mut rt = run_rt();
    loop {
        if rt.current == id {
            drop(rt);
            return;
        }
        let seen = wake.seen();
        drop(rt);
        wake.wait_after(seen);
        rt = run_rt();
    }
}

fn task_thread_main(id: u64, thunk: u64, args: Vec<u64>, wake: std::sync::Arc<AwaitWake>) {
    TASK_ID.with(|c| c.set(id));
    TASK_WAKE.with(|w| *w.borrow_mut() = Some(wake.clone()));
    wait_for_turn(id, &wake);
    let entry: extern "C" fn(*const u64) -> u64 = unsafe { std::mem::transmute(thunk as *const ()) };
    let result = entry(args.as_ptr());
    drop(args);
    finish_current_task(result);
}

fn finish_current_task(result: u64) {
    let me = current_task_id();
    let mut thread_arenas = take_current_arenas();
    let mut rt = run_rt();
    let cancelled = rt.tasks.get(&me).map(|t| t.cancelled).unwrap_or(false);
    let waiters;
    {
        let t = rt.tasks.get_mut(&me).expect("current task entry");
        t.done = true;
        t.result = result;
        t.result_cancelled = cancelled;
        t.owned_arenas.append(&mut thread_arenas);
        waiters = std::mem::take(&mut t.waiters);
    }
    for w in waiters {
        ready_push(&mut rt, w);
    }
    task_finished_note();
    loop {
        wake_due_timers(&mut rt);
        if let Some(next) = ready_pop(&mut rt) {
            rt.current = next;
            let next_wake = rt.tasks.get(&next).map(|t| t.wake.clone());
            if let Some(nw) = next_wake {
                nw.notify();
            }
            drop(rt);
            return;
        }
        if let Some((dl, _)) = rt.timers.iter().min().copied() {
            let now = Instant::now();
            if dl > now {
                let wait = dl - now;
                drop(rt);
                std::thread::sleep(wait);
                rt = run_rt();
                continue;
            }
        }
        drop(rt);
        fault("deadlock: all tasks are blocked");
    }
}

fn take_finished_task(rt: &mut RtState, id: u64) -> Option<TaskEntry> {
    let t = rt.tasks.remove(&id)?;
    if let Some(p) = t.parent {
        if let Some(pt) = rt.tasks.get_mut(&p) {
            pt.children.remove(&id);
            for frame in &mut pt.scopes {
                frame.retain(|c| *c != id);
            }
        }
    }
    task_evicted_note();
    Some(t)
}

fn dispose_task(t: TaskEntry) {
    if let Some(handle) = t.thread {
        if handle.thread().id() != std::thread::current().id() {
            let _ = handle.join();
        }
    }
    drop(t.owned_arenas);
}

fn request_cancel_locked(rt: &mut RtState, id: u64) {
    let (children, wake) = {
        let Some(t) = rt.tasks.get_mut(&id) else {
            return;
        };
        if t.done {
            return;
        }
        t.cancelled = true;
        let children: Vec<u64> = t.children.iter().copied().collect();
        let wake = id != rt.current;
        (children, wake)
    };
    if wake {
        ready_push(rt, id);
    }
    for c in children {
        request_cancel_locked(rt, c);
    }
}

fn decode_timeout_ms(value: u64) -> Option<u64> {
    if is_small(value) {
        let v = decode_small(value);
        if v == -1 {
            return None;
        }
        if v < -1 {
            fault("timeout_ms must be >= -1");
        }
        return Some(v as u64);
    }
    if value == 0 {
        return Some(0);
    }
    let text = decode(value).text();
    if text == "-1" {
        return None;
    }
    if text.starts_with('-') {
        fault("timeout_ms must be >= -1");
    }
    Some(text.parse::<u64>().unwrap_or(u64::MAX / 4))
}

fn deadline_from(timeout_ms: u64) -> Option<Instant> {
    decode_timeout_ms(timeout_ms).map(|ms| {
        let capped = ms.min(86_400_000u64 * 365);
        Instant::now() + Duration::from_millis(capped)
    })
}

fn take_message(rt: &mut RtState, ch: u64) -> Option<(u32, Message)> {
    let c = rt.channels.get_mut(&ch)?;
    let msg = c.queue.pop_front()?;
    let desc = c.desc;
    Some((desc, msg))
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_task_scope_enter() -> u64 {
    let me = current_task_id();
    let mut rt = run_rt();
    if let Some(t) = rt.tasks.get_mut(&me) {
        t.scopes.push(Vec::new());
    }
    0
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_task_scope_exit() -> u64 {
    let me = current_task_id();
    let frame = {
        let mut rt = run_rt();
        let frame = rt
            .tasks
            .get_mut(&me)
            .and_then(|t| t.scopes.pop())
            .unwrap_or_default();
        let cancelled = rt.tasks.get(&me).is_some_and(|t| t.cancelled);
        if cancelled {
            for &c in &frame {
                request_cancel_locked(&mut rt, c);
            }
        }
        frame
    };
    for child in frame {
        loop {
            let mut rt = run_rt();
            if !rt.tasks.contains_key(&child) {
                break;
            }
            let done = rt.tasks.get(&child).is_some_and(|t| t.done);
            if done {
                let t = take_finished_task(&mut rt, child).unwrap();
                drop(rt);
                dispose_task(t);
                break;
            }
            let cancelled = rt.tasks.get(&me).is_some_and(|t| t.cancelled);
            if cancelled {
                request_cancel_locked(&mut rt, child);
            }
            if let Some(t) = rt.tasks.get_mut(&child) {
                if !t.waiters.contains(&me) {
                    t.waiters.push(me);
                }
            }
            drop(rt);
            block_current();
        }
    }
    0
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_task_cancelled() -> u64 {
    if TASK_ID.with(|c| c.get()) == 0 {
        return 0;
    }
    let me = current_task_id();
    let rt = run_rt();
    let cancelled = rt.tasks.get(&me).is_some_and(|t| t.cancelled);
    bool_value(cancelled)
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_channel_new(elem_desc: u64) -> u64 {
    let mut rt = run_rt();
    let id = rt.next_channel;
    rt.next_channel += 1;
    rt.channels.insert(
        id,
        ChannelState {
            desc: elem_desc as u32,
            queue: std::collections::VecDeque::new(),
            closed: false,
            waiters: Vec::new(),
        },
    );
    id
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_channel_send(ch: u64, value: u64) -> u64 {
    let me = current_task_id();
    let desc = {
        let rt = run_rt();
        if rt.tasks.get(&me).is_some_and(|t| t.cancelled) {
            return 0;
        }
        let Some(c) = rt.channels.get(&ch) else {
            drop(rt);
            fault("invalid channel handle");
        };
        if c.closed {
            drop(rt);
            fault("send on closed channel");
        }
        c.desc
    };
    let (arena, copied) = detached_copy(desc, value);
    let mut rt = run_rt();
    if let Some(c) = rt.channels.get_mut(&ch) {
        if c.closed {
            drop(rt);
            fault("send on closed channel");
        }
        c.queue.push_back(Message {
            desc,
            value: copied,
            arenas: vec![arena],
        });
        let ws = std::mem::take(&mut c.waiters);
        for w in ws {
            ready_push(&mut rt, w);
        }
    }
    0
}

fn channel_recv_impl(ch: u64, blocking: bool) -> u64 {
    let me = current_task_id();
    loop {
        let mut rt = run_rt();
        if rt.tasks.get(&me).is_some_and(|t| t.cancelled) {
            drop(rt);
            return make_tagged(0, 0);
        }
        let Some(c) = rt.channels.get(&ch) else {
            drop(rt);
            fault("invalid channel handle");
        };
        let desc = c.desc;
        let closed = c.closed;
        let has_msg = !c.queue.is_empty();
        if has_msg {
            let msg = take_message(&mut rt, ch).unwrap().1;
            drop(rt);
            let copied = deep_copy(desc, msg.value);
            drop(msg);
            return make_tagged(1, copied);
        }
        if closed {
            drop(rt);
            return make_tagged(0, 0);
        }
        if !blocking {
            drop(rt);
            return make_tagged(0, 0);
        }
        if let Some(c) = rt.channels.get_mut(&ch) {
            if !c.waiters.contains(&me) {
                c.waiters.push(me);
            }
        }
        drop(rt);
        block_current();
        let mut rt = run_rt();
        if let Some(c) = rt.channels.get_mut(&ch) {
            c.waiters.retain(|w| *w != me);
        }
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_channel_recv(ch: u64) -> u64 {
    channel_recv_impl(ch, true)
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_channel_try_recv(ch: u64) -> u64 {
    channel_recv_impl(ch, false)
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_channel_close(ch: u64) -> u64 {
    let mut rt = run_rt();
    let Some(c) = rt.channels.get_mut(&ch) else {
        drop(rt);
        fault("invalid channel handle");
    };
    c.closed = true;
    let ws = std::mem::take(&mut c.waiters);
    for w in ws {
        ready_push(&mut rt, w);
    }
    0
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_channel_is_closed(ch: u64) -> u64 {
    let rt = run_rt();
    let Some(c) = rt.channels.get(&ch) else {
        drop(rt);
        fault("invalid channel handle");
    };
    bool_value(c.closed)
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_select_recv(channels_list: u64, timeout_ms: u64) -> u64 {
    let me = current_task_id();
    let arr = array_ref(channels_list);
    let mut handles = Vec::with_capacity(arr.len as usize);
    for i in 0..arr.len as usize {
        handles.push(unsafe { *arr.data.add(i) });
    }
    {
        let rt = run_rt();
        for &h in &handles {
            if !rt.channels.contains_key(&h) {
                drop(rt);
                fault("invalid channel handle in select_recv");
            }
        }
    }
    let deadline = deadline_from(timeout_ms);
    loop {
        let mut rt = run_rt();
        if rt.tasks.get(&me).is_some_and(|t| t.cancelled) {
            drop(rt);
            return make_tagged(0, 0);
        }
        let mut found: Option<(u64, u32)> = None;
        let mut all_closed = !handles.is_empty();
        for &h in &handles {
            let c = rt.channels.get(&h).unwrap();
            if !c.queue.is_empty() {
                found = Some((h, c.desc));
                break;
            }
            if !c.closed {
                all_closed = false;
            }
        }
        if let Some((h, desc)) = found {
            let msg = take_message(&mut rt, h).unwrap().1;
            drop(rt);
            let copied = deep_copy(desc, msg.value);
            drop(msg);
            return make_tagged(1, copied);
        }
        if handles.is_empty() || all_closed {
            drop(rt);
            return make_tagged(0, 0);
        }
        if let Some(dl) = deadline {
            if Instant::now() >= dl {
                drop(rt);
                return make_tagged(0, 0);
            }
            rt.timers.push((dl, me));
        }
        for &h in &handles {
            if let Some(c) = rt.channels.get_mut(&h) {
                if !c.waiters.contains(&me) {
                    c.waiters.push(me);
                }
            }
        }
        drop(rt);
        block_current();
        let mut rt = run_rt();
        for &h in &handles {
            if let Some(c) = rt.channels.get_mut(&h) {
                c.waiters.retain(|w| *w != me);
            }
        }
        rt.timers.retain(|(_, id)| *id != me);
        if let Some(dl) = deadline {
            if Instant::now() >= dl {
                drop(rt);
                return make_tagged(0, 0);
            }
        }
    }
}

fn await_impl(task_id: u64, timeout_ms: Option<u64>) -> u64 {
    let me = current_task_id();
    let deadline = timeout_ms.and_then(deadline_from);
    loop {
        let mut rt = run_rt();
        if rt.tasks.get(&me).is_some_and(|t| t.cancelled) {
            drop(rt);
            return make_tagged(0, 0);
        }
        if !rt.tasks.contains_key(&task_id) {
            drop(rt);
            fault("await on invalid or already joined task");
        }
        let done = rt.tasks.get(&task_id).unwrap().done;
        if done {
            let (cancelled, desc, value) = {
                let t = rt.tasks.get(&task_id).unwrap();
                (t.result_cancelled, t.result_desc, t.result)
            };
            let copied = if !cancelled && desc != u32::MAX {
                Some(deep_copy(desc, value))
            } else {
                None
            };
            let t = take_finished_task(&mut rt, task_id).unwrap();
            drop(rt);
            dispose_task(t);
            return match copied {
                Some(v) => make_tagged(1, v),
                None => make_tagged(0, 0),
            };
        }
        if let Some(dl) = deadline {
            if Instant::now() >= dl {
                drop(rt);
                return make_tagged(0, 0);
            }
            rt.timers.push((dl, me));
        }
        if let Some(t) = rt.tasks.get_mut(&task_id) {
            if !t.waiters.contains(&me) {
                t.waiters.push(me);
            }
        }
        drop(rt);
        block_current();
        let mut rt = run_rt();
        rt.timers.retain(|(_, id)| *id != me);
        if let Some(t) = rt.tasks.get_mut(&task_id) {
            t.waiters.retain(|w| *w != me);
        }
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_await(task_id: u64) -> u64 {
    await_impl(task_id, None)
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_await_timeout(task_id: u64, timeout_ms: u64) -> u64 {
    await_impl(task_id, Some(timeout_ms))
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_cancel(task_id: u64) -> u64 {
    let mut rt = run_rt();
    request_cancel_locked(&mut rt, task_id);
    0
}

#[unsafe(no_mangle)]
pub extern "C" fn axiom_spawn(
    thunk: u64,
    nargs: u64,
    ret_desc: u64,
    d0: u64,
    v0: u64,
    d1: u64,
    v1: u64,
    d2: u64,
    v2: u64,
    d3: u64,
    v3: u64,
    d4: u64,
    v4: u64,
    d5: u64,
    v5: u64,
    d6: u64,
    v6: u64,
    d7: u64,
    v7: u64,
) -> u64 {
    let parent = current_task_id();
    let n = nargs as usize;
    if n > 8 {
        fault("spawn supports at most 8 arguments");
    }
    let descs = [d0, d1, d2, d3, d4, d5, d6, d7];
    let vals = [v0, v1, v2, v3, v4, v5, v6, v7];
    let mut arg_arenas = Vec::with_capacity(n);
    let mut args = Vec::with_capacity(n);
    for i in 0..n {
        let (arena, copied) = detached_copy(descs[i] as u32, vals[i]);
        arg_arenas.push(arena);
        args.push(copied);
    }
    let wake = AwaitWake::new();
    let mut rt = run_rt();
    let id = rt.next_task;
    rt.next_task += 1;
    rt.tasks.insert(
        id,
        TaskEntry {
            parent: Some(parent),
            wake: wake.clone(),
            done: false,
            cancelled: false,
            result_cancelled: false,
            result_desc: ret_desc as u32,
            result: 0,
            owned_arenas: arg_arenas,
            waiters: Vec::new(),
            scopes: vec![Vec::new()],
            children: std::collections::BTreeSet::new(),
            thread: None,
        },
    );
    if let Some(p) = rt.tasks.get_mut(&parent) {
        p.children.insert(id);
        if let Some(frame) = p.scopes.last_mut() {
            frame.push(id);
        } else {
            p.scopes.push(vec![id]);
        }
    }
    let t_wake = wake.clone();
    let builder = std::thread::Builder::new().name(format!("axiom-task-{id}"));
    let handle = builder
        .spawn(move || task_thread_main(id, thunk, args, t_wake))
        .unwrap_or_else(|e| fault(&format!("cannot start task thread: {e}")));
    if let Some(t) = rt.tasks.get_mut(&id) {
        t.thread = Some(handle);
    }
    ready_push(&mut rt, id);
    task_created_note();
    drop(rt);
    id
}

#[cfg(not(axiom_service))]
unsafe extern "C" {
    fn axiom_entry(args: *const u64, out: *mut u64) -> i64;
}

#[cfg(not(axiom_service))]
fn run() -> Result<(), (i32, String)> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.len() != PARAM_KINDS.len() {
        return Err((
            2,
            format!(
                "expected {} argument(s), got {}",
                PARAM_KINDS.len(),
                args.len()
            ),
        ));
    }
    let mut values = Vec::with_capacity(args.len());
    for ((text, kind), (min, max)) in args
        .iter()
        .zip(PARAM_KINDS.iter())
        .zip(PARAM_BOUNDS.iter())
    {
        match *kind {
            1 => match text.as_str() {
                "true" => values.push(1u64),
                "false" => values.push(0u64),
                _ => return Err((2, format!("expected true or false, got {text}"))),
            },
            2 => values.push(parse_array_int(text, min, max)?),
            3 => values.push(parse_array_bool(text)?),
            4 => values.push(make_text(text.clone())),
            5 => match protocol_codec::hex_decode(text) {
                Ok(bytes) => values.push(make_bytes(bytes)),
                Err(error) => return Err((2, format!("invalid hex Bytes argument: {error}"))),
            },
            _ => {
                let value =
                    Big::parse(text).map_err(|e| (2, format!("invalid integer {text:?}: {e}")))?;
                values.push(encode_big(value));
            }
        }
    }
    let mut out = 0u64;
    let status = unsafe { axiom_entry(values.as_ptr(), &mut out) };
    match status {
        0 => {}
        2 => return Err((2, "input out of domain".into())),
        3 => return Err((3, "precondition violated".into())),
        code => return Err((4, format!("runtime failure ({code})"))),
    }
    match RESULT_KIND {
        2 => {}
        1 => match out {
            0 => println!("false"),
            1 => println!("true"),
            _ => return Err((4, "invalid boolean result".into())),
        },
        4 => println!("{}", text_ref(out)),
        5 => println!("{}", protocol_codec::hex_encode(bytes_ref(out))),
        _ if is_small(out) => println!("{}", decode_small(out)),
        _ if out == 0 => return Err((4, "invalid integer result".into())),
        _ => {
            let value = unsafe { &*(out as *const Big) };
            println!("{}", value.text());
        }
    }
    print_arena_stats();
    Ok(())
}

#[cfg(not(axiom_service))]
fn main() {
    if let Err((code, message)) = run() {
        eprintln!("error: {message}");
        std::process::exit(code);
    }
}
