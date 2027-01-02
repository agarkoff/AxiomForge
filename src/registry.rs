//! Single source of truth for built-in functions, types and effects.
//!
//! The parser, type checker, code generator and registry inspection commands
//! (`axiom map` / `axiom show`) read the same tables declared here.
use super::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum BuiltinKind {
    Function,
    Proc,
    Special,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum ParamTy {
    Int,
    Bool,
    Text,
    OptionInt,
    OptionText,
    NetworkRequest,
    ResultHttpResponseNetworkError,
    TaskAny,
    ChannelAny,
    ListChannelAny,
}

impl ParamTy {
    pub(super) fn ty(self) -> Ty {
        match self {
            Self::Int => Ty::Int(None, None),
            Self::Bool => Ty::Bool,
            Self::Text => Ty::Text,
            Self::OptionInt => Ty::Option(Box::new(Ty::Int(None, None))),
            Self::OptionText => Ty::Option(Box::new(Ty::Text)),
            Self::NetworkRequest => Ty::Record("NetworkRequest".into()),
            Self::ResultHttpResponseNetworkError => Ty::Result(
                Box::new(Ty::Record("HttpResponse".into())),
                Box::new(Ty::Enum("NetworkError".into())),
            ),
            Self::TaskAny => Ty::Task(Box::new(Ty::Int(None, None))),
            Self::ChannelAny => Ty::Channel(Box::new(Ty::Int(None, None))),
            Self::ListChannelAny => Ty::List(Box::new(Ty::Channel(Box::new(Ty::Int(None, None))))),
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) struct ProcSig {
    pub params: &'static [ParamTy],
    pub result: Option<ParamTy>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum BuiltinFn {
    Old,
    Length,
    Slice,
    StartsWith,
    EndsWith,
    TextIndexOf,
    Split,
    Join,
    Concat,
    Trim,
    IntToText,
    ParseInt,
    ParseBool,
    ListEmpty,
    ListSingleton,
    ListPrepend,
    ListAppend,
    ListHead,
    ListTail,
    ListReverse,
    ListSlice,
    ListContains,
    ListIndexOf,
    ListInsert,
    ListRemove,
    ListSort,
    ArrayToList,
    ListToArray,
    MapEmpty,
    MapPut,
    MapGet,
    MapContains,
    MapSize,
    MapRemove,
    MapKeys,
    MapValues,
    MapMerge,
    SetEmpty,
    SetInsert,
    SetRemove,
    SetContains,
    SetSize,
    JsonParse,
    JsonEncode,
    JsonDecimal,
    JsonDecimalText,
    ToOwned,
    TextToBytes,
    BytesToText,
    BytesToHex,
    BytesFromHex,
    BytesToBase64,
    BytesFromBase64,
    PercentEncode,
    PercentDecode,
    UrlParse,
    UrlFormat,
    UrlParseQuery,
    UrlFormatQuery,
    HttpParseRequest,
    HttpFormatRequest,
    HttpParseResponse,
    HttpFormatResponse,
    HttpHeaderGet,
    HttpHeaderPut,
    HttpHeaderRemove,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum BuiltinProc {
    ReadLine,
    Print,
    Println,
    PrintlnInt,
    PrintlnBool,
    ReadFile,
    WriteFile,
    NowMs,
    SleepMs,
    RandomBounded,
    SchedulerNew,
    SchedulerSchedule,
    SchedulerCancel,
    SchedulerNextDue,
    SchedulerTake,
    NetworkRequest,
    NetworkRetry,
    ChannelNew,
    ChannelSend,
    ChannelRecv,
    ChannelTryRecv,
    ChannelClose,
    ChannelIsClosed,
    SelectRecv,
    Await,
    AwaitTimeout,
    Cancel,
    TaskCancelled,
}

#[derive(Debug)]
pub(super) struct Builtin {
    pub name: &'static str,
    pub kind: BuiltinKind,
    pub fn_id: Option<BuiltinFn>,
    pub proc_id: Option<BuiltinProc>,
    pub signature: &'static str,
    pub effect: Option<&'static str>,
    pub contracts: &'static [&'static str],
    pub docs: &'static str,
    pub limits: &'static str,
    pub since: &'static str,
    pub proc_sig: Option<ProcSig>,
}

const fn func(
    fn_id: BuiltinFn,
    name: &'static str,
    signature: &'static str,
    contracts: &'static [&'static str],
    docs: &'static str,
    limits: &'static str,
    since: &'static str,
) -> Builtin {
    Builtin {
        name,
        kind: BuiltinKind::Function,
        fn_id: Some(fn_id),
        proc_id: None,
        signature,
        effect: None,
        contracts,
        docs,
        limits,
        since,
        proc_sig: None,
    }
}

const fn special(
    fn_id: BuiltinFn,
    name: &'static str,
    signature: &'static str,
    docs: &'static str,
    limits: &'static str,
    since: &'static str,
) -> Builtin {
    Builtin {
        name,
        kind: BuiltinKind::Special,
        fn_id: Some(fn_id),
        proc_id: None,
        signature,
        effect: None,
        contracts: &[],
        docs,
        limits,
        since,
        proc_sig: None,
    }
}

#[allow(clippy::too_many_arguments)]
const fn proc(
    proc_id: BuiltinProc,
    name: &'static str,
    signature: &'static str,
    params: &'static [ParamTy],
    result: Option<ParamTy>,
    effect: &'static str,
    contracts: &'static [&'static str],
    docs: &'static str,
    limits: &'static str,
    since: &'static str,
) -> Builtin {
    Builtin {
        name,
        kind: BuiltinKind::Proc,
        fn_id: None,
        proc_id: Some(proc_id),
        signature,
        effect: Some(effect),
        contracts,
        docs,
        limits,
        since,
        proc_sig: Some(ProcSig { params, result }),
    }
}

pub(super) const BUILTINS: &[Builtin] = &[
    func(
        BuiltinFn::Length,
        "length",
        "length(value: Text | Bytes | Array<T> | Slice<T> | List<T>) -> Integer",
        &["0 <= result"],
        "Длина текста в символах Unicode, Bytes в байтах, массива, среза или списка.",
        "Для Text длина считается в символах Unicode, для Bytes — в байтах UTF-8.",
        "6a",
    ),
    func(
        BuiltinFn::Slice,
        "slice",
        "slice(value: Text | Bytes | Array<T> | Slice<T>, lo: Integer, hi: Integer) -> Text | Bytes | Slice<T>",
        &["0 <= lo <= hi <= length(value)"],
        "Срез текста (в символах Unicode), срез Bytes (в байтах) либо снимок элементов массива в полуинтервале [lo, hi).",
        "Срез массива в текущем рантайме является неизменяемым снимком.",
        "6a",
    ),
    func(
        BuiltinFn::StartsWith,
        "starts_with",
        "starts_with(text: Text, prefix: Text) -> Bool",
        &[],
        "Проверяет, начинается ли текст с данного префикса.",
        "",
        "6a",
    ),
    func(
        BuiltinFn::EndsWith,
        "ends_with",
        "ends_with(text: Text, suffix: Text) -> Bool",
        &[],
        "Проверяет, заканчивается ли текст данным суффиксом.",
        "",
        "6a.2",
    ),
    func(
        BuiltinFn::TextIndexOf,
        "text_index_of",
        "text_index_of(text: Text, pattern: Text) -> Integer",
        &["result >= -1", "result <= length(text)"],
        "Индекс первого вхождения подстроки в символах Unicode или -1; пустая подстрока находится в позиции 0.",
        "",
        "6a.2",
    ),
    func(
        BuiltinFn::Split,
        "split",
        "split(text: Text, separator: Text) -> List<Text>",
        &["length(result) >= 1"],
        "Разбивает текст по разделителю; для пустого разделителя возвращает одноэлементный список.",
        "В SMT-модели функция аксиоматизирована, конкретное поведение даёт рантайм.",
        "6a.2",
    ),
    func(
        BuiltinFn::Join,
        "join",
        "join(parts: List<Text>, separator: Text) -> Text",
        &["join(split(text, separator), separator) == text"],
        "Склеивает список текстов через разделитель.",
        "В SMT-модели функция аксиоматизирована, конкретное поведение даёт рантайм.",
        "6a.2",
    ),
    func(
        BuiltinFn::Concat,
        "concat",
        "concat(left: Text | Bytes, right: Text | Bytes) -> Text | Bytes",
        &[],
        "Конкатенация двух текстов (то же, что оператор + для Text) или двух Bytes.",
        "",
        "6a",
    ),
    func(
        BuiltinFn::Trim,
        "trim",
        "trim(text: Text) -> Text",
        &[],
        "Удаляет пробельные символы по краям текста.",
        "",
        "6a",
    ),
    func(
        BuiltinFn::IntToText,
        "int_to_text",
        "int_to_text(value: Integer) -> Text",
        &[],
        "Десятичное представление точного целого.",
        "",
        "6a",
    ),
    func(
        BuiltinFn::ParseInt,
        "parse_int",
        "parse_int(text: Text) -> Result<Integer, Text>",
        &[],
        "Разбирает точное целое произвольной длины или возвращает текст ошибки.",
        "Разбор — доверенная часть рантайма и аксиоматизирован в SMT.",
        "6a",
    ),
    func(
        BuiltinFn::ParseBool,
        "parse_bool",
        "parse_bool(text: Text) -> Result<Bool, Text>",
        &[],
        "Разбирает true/false или возвращает текст ошибки.",
        "",
        "6a",
    ),
    func(
        BuiltinFn::ListEmpty,
        "list_empty",
        "list_empty() -> List<T>",
        &[],
        "Пустой неизменяемый список; требует контекста типа List<T>.",
        "",
        "6a.2",
    ),
    func(
        BuiltinFn::ListSingleton,
        "list_singleton",
        "list_singleton(x: T) -> List<T>",
        &[],
        "Одноэлементный список; требует контекста типа List<T>.",
        "",
        "6a.2",
    ),
    func(
        BuiltinFn::ListPrepend,
        "list_prepend",
        "list_prepend(x: T, xs: List<T>) -> List<T>",
        &[],
        "Добавляет элемент в начало списка.",
        "",
        "6a.2",
    ),
    func(
        BuiltinFn::ListAppend,
        "list_append",
        "list_append(xs: List<T>, ys: List<T>) -> List<T>",
        &[],
        "Конкатенация двух списков.",
        "Поддерживаются структурное равенство ==/!= и лексикографическое сравнение <, <=, >, >=.",
        "6a.2",
    ),
    func(
        BuiltinFn::ListHead,
        "list_head",
        "list_head(xs: List<T>) -> Option<T>",
        &[],
        "Первый элемент списка или None для пустого списка.",
        "В SMT модель аксиоматизирована через list_get.",
        "6a.2",
    ),
    func(
        BuiltinFn::ListTail,
        "list_tail",
        "list_tail(xs: List<T>) -> List<T>",
        &[],
        "Список без первого элемента; для пустого списка — пустой список.",
        "",
        "6a.2",
    ),
    func(
        BuiltinFn::ListReverse,
        "list_reverse",
        "list_reverse(xs: List<T>) -> List<T>",
        &[],
        "Список в обратном порядке.",
        "",
        "6a.2",
    ),
    func(
        BuiltinFn::ListSlice,
        "list_slice",
        "list_slice(xs: List<T>, lo: Integer, hi: Integer) -> List<T>",
        &[],
        "Срез списка [lo, hi) с проверкой границ.",
        "Обязательство 0 <= lo <= hi <= length(xs).",
        "6a.2",
    ),
    func(
        BuiltinFn::ListContains,
        "list_contains",
        "list_contains(xs: List<T>, x: T) -> Bool",
        &[],
        "Проверяет вхождение элемента по структурному равенству.",
        "Элементы Array/Slice не поддерживаются.",
        "6a.2",
    ),
    func(
        BuiltinFn::ListIndexOf,
        "list_index_of",
        "list_index_of(xs: List<T>, x: T) -> Integer",
        &[],
        "Индекс первого вхождения элемента или -1.",
        "Элементы Array/Slice не поддерживаются.",
        "6a.2",
    ),
    func(
        BuiltinFn::ListInsert,
        "list_insert",
        "list_insert(xs: List<T>, idx: Integer, x: T) -> Option<List<T>>",
        &[],
        "Вставляет элемент перед позицией idx; None, если idx вне 0..=length(xs).",
        "",
        "6a.2",
    ),
    func(
        BuiltinFn::ListRemove,
        "list_remove",
        "list_remove(xs: List<T>, idx: Integer) -> Option<List<T>>",
        &[],
        "Удаляет элемент по индексу; None, если idx вне 0..length(xs).",
        "",
        "6a.2",
    ),
    func(
        BuiltinFn::ListSort,
        "list_sort",
        "list_sort(xs: List<T>) -> List<T>",
        &[],
        "Стабильная сортировка списка по возрастанию.",
        "Только List<Integer> или List<Text>.",
        "6a.2",
    ),
    func(
        BuiltinFn::ArrayToList,
        "array_to_list",
        "array_to_list(xs: Array<T>) -> List<T>",
        &[],
        "Неизменяемая копия массива или среза в виде списка.",
        "Принимает Array<T> или Slice<T>.",
        "6a.2",
    ),
    func(
        BuiltinFn::ListToArray,
        "list_to_array",
        "list_to_array(xs: List<T>) -> Array<T>",
        &[],
        "Новый изменяемый массив с элементами списка.",
        "",
        "6a.2",
    ),
    func(
        BuiltinFn::MapEmpty,
        "map_empty",
        "map_empty() -> Map<K, V>",
        &[],
        "Пустое неизменяемое отображение; требует контекста типа Map<K, V>.",
        "Ключи Map: Bool, Integer, Text или структурный тип без Array/Slice.",
        "6a.2",
    ),
    func(
        BuiltinFn::MapPut,
        "map_put",
        "map_put(m: Map<K, V>, k: K, v: V) -> Map<K, V>",
        &[],
        "Возвращает отображение с заменённым или добавленным ключом.",
        "Порядок ключей — порядок первого добавления; замена значения порядок не меняет.",
        "6a.2",
    ),
    func(
        BuiltinFn::MapGet,
        "map_get",
        "map_get(m: Map<K, V>, k: K) -> Option<V>",
        &[],
        "Значение по ключу или None.",
        "",
        "6a.2",
    ),
    func(
        BuiltinFn::MapContains,
        "map_contains",
        "map_contains(m: Map<K, V>, k: K) -> Bool",
        &[],
        "Проверяет наличие ключа в отображении.",
        "",
        "6a.2",
    ),
    func(
        BuiltinFn::MapSize,
        "map_size",
        "map_size(m: Map<K, V>) -> Integer",
        &["0 <= result"],
        "Число пар в отображении.",
        "",
        "6a.2",
    ),
    func(
        BuiltinFn::MapRemove,
        "map_remove",
        "map_remove(m: Map<K, V>, k: K) -> Map<K, V>",
        &[],
        "Отображение без ключа k.",
        "",
        "6a.2",
    ),
    func(
        BuiltinFn::MapKeys,
        "map_keys",
        "map_keys(m: Map<K, V>) -> List<K>",
        &["length(result) == map_size(m)"],
        "Ключи отображения в детерминированном порядке вставки.",
        "Порядок — порядок первого добавления ключа.",
        "6a.2",
    ),
    func(
        BuiltinFn::MapValues,
        "map_values",
        "map_values(m: Map<K, V>) -> List<V>",
        &["length(result) == map_size(m)"],
        "Значения отображения в порядке ключей.",
        "",
        "6a.2",
    ),
    func(
        BuiltinFn::MapMerge,
        "map_merge",
        "map_merge(a: Map<K, V>, b: Map<K, V>) -> Map<K, V>",
        &[],
        "Объединение отображений: значения b заменяют значения a при совпадении ключей.",
        "Новые ключи из b добавляются в конец в порядке b.",
        "6a.2",
    ),
    func(
        BuiltinFn::SetEmpty,
        "set_empty",
        "set_empty() -> Set<T>",
        &[],
        "Пустое неизменяемое множество; требует контекста типа Set<T>.",
        "Элементы Set: Bool, Integer или Text.",
        "6a.2",
    ),
    func(
        BuiltinFn::SetInsert,
        "set_insert",
        "set_insert(s: Set<T>, x: T) -> Set<T>",
        &[],
        "Возвращает множество с добавленным элементом; повторное добавление идемпотентно.",
        "Элементы Set: Bool, Integer или Text.",
        "6a.2",
    ),
    func(
        BuiltinFn::SetRemove,
        "set_remove",
        "set_remove(s: Set<T>, x: T) -> Set<T>",
        &[],
        "Возвращает множество без указанного элемента; отсутствие элемента допустимо.",
        "Элементы Set: Bool, Integer или Text.",
        "6a.2",
    ),
    func(
        BuiltinFn::SetContains,
        "set_contains",
        "set_contains(s: Set<T>, x: T) -> Bool",
        &[],
        "Проверяет наличие элемента во множестве.",
        "",
        "6a.2",
    ),
    func(
        BuiltinFn::SetSize,
        "set_size",
        "set_size(s: Set<T>) -> Integer",
        &["0 <= result"],
        "Число элементов множества.",
        "",
        "6a.2",
    ),
    func(
        BuiltinFn::JsonDecimal,
        "json_decimal",
        "json_decimal(text: Text) -> Result<Json, Text>",
        &[],
        "Разбирает JSON-число и возвращает канонический Json::Decimal (например, \"1.50\" -> \"1.5\", \"1e3\" -> \"1000.0\", \"-0.0\" -> \"0.0\").",
        "Принимает любой корректный JSON-номер, включая целое; ограничение длины канонической записи — 4096 символов.",
        "6a.2",
    ),
    func(
        BuiltinFn::JsonDecimalText,
        "json_decimal_text",
        "json_decimal_text(value: Json) -> Result<Text, Text>",
        &[],
        "Возвращает канонический текст Json::Decimal или типизированную ошибку для другого варианта Json.",
        "Проверяет и нормализует текст Decimal; лимит длины — 4096 символов.",
        "6a.2",
    ),
    func(
        BuiltinFn::ToOwned,
        "to_owned",
        "to_owned(value: view T | T) -> T",
        &[],
        "Возвращает собственное глубокое значение для заимствованного вида view T или значения T.",
        "Снимает заимствование и копирует значение в текущую арену.",
        "6c",
    ),
    func(
        BuiltinFn::JsonParse,
        "json_parse",
        "json_parse(text: Text) -> Result<Json, Text>",
        &[],
        "Разбирает JSON в значение Json или возвращает текст ошибки.",
        "JSON-числа только целые; в SMT функция аксиоматизирована, нативный парсер — доверенная часть рантайма.",
        "6a.2",
    ),
    func(
        BuiltinFn::JsonEncode,
        "json_encode",
        "json_encode(value: Json) -> Text",
        &["json_parse(json_encode(value)) == Ok(value)"],
        "Сериализует значение Json в компактный JSON.",
        "В SMT функция аксиоматизирована, нативный энкодер — доверенная часть рантайма.",
        "6a.2",
    ),
    func(
        BuiltinFn::TextToBytes,
        "text_to_bytes",
        "text_to_bytes(text: Text) -> Bytes",
        &[],
        "Кодирует текст UTF-8 в байты.",
        "",
        "6a.2",
    ),
    func(
        BuiltinFn::BytesToText,
        "bytes_to_text",
        "bytes_to_text(data: Bytes) -> Result<Text, Text>",
        &[],
        "Декодирует байты как строгий UTF-8; при ошибке возвращает непустой текст ошибки. Обратность text_to_bytes гарантируется рантаймом.",
        "Отдельные байты (в том числе невалидный UTF-8) декодируются через bytes_to_hex/bytes_from_hex и base64; в SMT функция не интерпретируется, кроме непустоты Err.",
        "6a.2",
    ),
    func(
        BuiltinFn::BytesToHex,
        "bytes_to_hex",
        "bytes_to_hex(data: Bytes) -> Text",
        &["length(bytes_to_hex(data)) == 2 * length(data)"],
        "Кодирует байты в hex-строку строчными буквами.",
        "",
        "6a.2",
    ),
    func(
        BuiltinFn::BytesFromHex,
        "bytes_from_hex",
        "bytes_from_hex(text: Text) -> Result<Bytes, Text>",
        &["bytes_from_hex(bytes_to_hex(data)) == Ok(data)"],
        "Разбирает hex-строку (регистр букв любой) в байты; нечётная длина или неверный символ — Err.",
        "",
        "6a.2",
    ),
    func(
        BuiltinFn::BytesToBase64,
        "bytes_to_base64",
        "bytes_to_base64(data: Bytes) -> Text",
        &[],
        "Кодирует байты в стандартный base64 (RFC 4648, алфавит +/, с =).",
        "",
        "6a.2",
    ),
    func(
        BuiltinFn::BytesFromBase64,
        "bytes_from_base64",
        "bytes_from_base64(text: Text) -> Result<Bytes, Text>",
        &["bytes_from_base64(bytes_to_base64(data)) == Ok(data)"],
        "Разбирает канонический base64 с обязательным выравниванием; ошибка алфавита/длины/паддинга — Err.",
        "",
        "6a.2",
    ),
    func(
        BuiltinFn::PercentEncode,
        "percent_encode",
        "percent_encode(text: Text) -> Text",
        &[],
        "Percent-кодирует UTF-8 байты текста по RFC 3986: незакодированы только A-Z a-z 0-9 - _ . ~.",
        "Пробел кодируется как %20, не как +.",
        "6a.2",
    ),
    func(
        BuiltinFn::PercentDecode,
        "percent_decode",
        "percent_decode(text: Text) -> Result<Text, Text>",
        &[],
        "Декодирует %XX-последовательности и требует валидный UTF-8; + остаётся плюсом (формальные запросы разбирает url_parse_query). Обратность percent_encode гарантируется рантаймом.",
        "В SMT функция не интерпретируется, кроме непустоты Err.",
        "6a.2",
    ),
    func(
        BuiltinFn::UrlParse,
        "url_parse",
        "url_parse(text: Text) -> Result<Url, Text>",
        &[],
        "Разбирает абсолютный URL scheme://host[:port]/path?query#fragment; scheme и host приводятся к нижнему регистру, пустой path становится /, port 0 означает отсутствие порта.",
        "Лимит 4096 байт; userinfo и нестандартный синтаксис отклоняются.",
        "6a.2",
    ),
    func(
        BuiltinFn::UrlFormat,
        "url_format",
        "url_format(url: Url) -> Text",
        &[],
        "Форматирует Url обратно в абсолютный URL; пустой path заменяется на /, port 0 опускается.",
        "",
        "6a.2",
    ),
    func(
        BuiltinFn::UrlParseQuery,
        "url_parse_query",
        "url_parse_query(query: Text) -> Result<Map<Text, Text>, Text>",
        &[],
        "Разбирает query string (без ведущего ? или с ним): пары key=value через &, percent-decoding с + = пробел, дубликаты ключа — последнее значение.",
        "Лимит 4096 байт и 256 параметров; пустое имя ключа и некорректный percent/UTF-8 — Err.",
        "6a.2",
    ),
    func(
        BuiltinFn::UrlFormatQuery,
        "url_format_query",
        "url_format_query(params: Map<Text, Text>) -> Result<Text, Text>",
        &[],
        "Форматирует параметры в каноническую query string, отсортированную по ключу, с percent-кодированием.",
        "Лимит 4096 байт и 256 параметров; пустое имя ключа — Err.",
        "6a.2",
    ),
    func(
        BuiltinFn::HttpParseRequest,
        "http_parse_request",
        "http_parse_request(wire: Bytes) -> Result<HttpRequest, Text>",
        &[],
        "Разбирает HTTP/1.0-1.1 запрос: request line, заголовки с регистронезависимой нормализацией имён в нижний регистр, Content-Length, chunked body, Host для HTTP/1.1; тело возвращается как Bytes.",
        "Лимиты: 65536 байт wire, 100 заголовков, имя 256, значение 8192, 1024 chunk-ов; допускается только origin-form path.",
        "6a.2",
    ),
    func(
        BuiltinFn::HttpFormatRequest,
        "http_format_request",
        "http_format_request(req: HttpRequest) -> Result<Bytes, Text>",
        &[],
        "Сериализует запрос в HTTP/1.1 wire-формат: нижний регистр имён заголовков, сортировка по имени, вычисляемый Content-Length, без Transfer-Encoding.",
        "Требует валидный method, path, отсутствие управляющих символов и заголовок Host.",
        "6a.2",
    ),
    func(
        BuiltinFn::HttpParseResponse,
        "http_parse_response",
        "http_parse_response(wire: Bytes) -> Result<HttpResponse, Text>",
        &[],
        "Разбирает HTTP/1.0-1.1 ответ: статусную строку, заголовки с нормализацией имён, Content-Length или chunked body; без длины тело читается до конца входа.",
        "Статус 100..599; лимиты те же, что у http_parse_request.",
        "6a.2",
    ),
    func(
        BuiltinFn::HttpFormatResponse,
        "http_format_response",
        "http_format_response(resp: HttpResponse) -> Result<Bytes, Text>",
        &[],
        "Сериализует ответ в HTTP/1.1 wire-формат с канонической причиной статуса, отсортированными заголовками и вычисляемым Content-Length.",
        "",
        "6a.2",
    ),
    func(
        BuiltinFn::HttpHeaderGet,
        "http_header_get",
        "http_header_get(headers: Map<Text, Text>, name: Text) -> Option<Text>",
        &[],
        "Регистронезависимый поиск HTTP-заголовка; точное совпадение с ключом в нижнем регистре имеет приоритет.",
        "",
        "6a.2",
    ),
    func(
        BuiltinFn::HttpHeaderPut,
        "http_header_put",
        "http_header_put(headers: Map<Text, Text>, name: Text, value: Text) -> Map<Text, Text>",
        &["http_header_get(http_header_put(headers, name, value), name) == Some(value)"],
        "Заменяет все регистровые варианты заголовка и записывает имя в нижнем регистре.",
        "",
        "6a.2",
    ),
    func(
        BuiltinFn::HttpHeaderRemove,
        "http_header_remove",
        "http_header_remove(headers: Map<Text, Text>, name: Text) -> Map<Text, Text>",
        &["http_header_get(http_header_remove(headers, name), name) == None"],
        "Удаляет все регистровые варианты HTTP-заголовка.",
        "",
        "6a.2",
    ),
    special(
        BuiltinFn::Old,
        "old",
        "old(expr: T) -> T",
        "Значение выражения до вызова или в начале итерации; допустим только в ensure и постусловиях.",
        "Запрещён в инвариантах цикла и в обычных выражениях; в SMT подставляется состояние до вызова.",
        "6a",
    ),
    proc(
        BuiltinProc::ReadLine,
        "read_line",
        "read_line() -> Option<Text>",
        &[],
        Some(ParamTy::OptionText),
        "console",
        &[],
        "Читает очередную строку стандартного ввода; конец ввода — None.",
        "Ошибка ввода-вывода завершает программу кодом 4.",
        "6a",
    ),
    proc(
        BuiltinProc::Print,
        "print",
        "print(text: Text)",
        &[ParamTy::Text],
        None,
        "console",
        &[],
        "Пишет текст в стандартный вывод без перевода строки.",
        "",
        "6a",
    ),
    proc(
        BuiltinProc::Println,
        "println",
        "println(text: Text)",
        &[ParamTy::Text],
        None,
        "console",
        &[],
        "Пишет текст в стандартный вывод с переводом строки.",
        "",
        "6a",
    ),
    proc(
        BuiltinProc::PrintlnInt,
        "println_int",
        "println_int(value: Integer)",
        &[ParamTy::Int],
        None,
        "console",
        &[],
        "Печатает точное целое с переводом строки.",
        "",
        "6a",
    ),
    proc(
        BuiltinProc::PrintlnBool,
        "println_bool",
        "println_bool(value: Bool)",
        &[ParamTy::Bool],
        None,
        "console",
        &[],
        "Печатает true или false с переводом строки.",
        "",
        "6a",
    ),
    proc(
        BuiltinProc::ReadFile,
        "read_file",
        "read_file(path: Text) -> Text",
        &[ParamTy::Text],
        Some(ParamTy::Text),
        "file",
        &[],
        "Читает файл целиком как UTF-8 текст.",
        "Ошибка чтения завершает программу кодом 4.",
        "6a",
    ),
    proc(
        BuiltinProc::WriteFile,
        "write_file",
        "write_file(path: Text, text: Text)",
        &[ParamTy::Text, ParamTy::Text],
        None,
        "file",
        &[],
        "Записывает UTF-8 текст в файл.",
        "Ошибка записи завершает программу кодом 4.",
        "6a",
    ),
    proc(
        BuiltinProc::NowMs,
        "now_ms",
        "now_ms() -> Integer",
        &[],
        Some(ParamTy::Int),
        "clock",
        &["result >= 0"],
        "Текущее монотонное время в миллисекундах.",
        "Монотонность последовательных вызовов проверяется рантайм-тестами и аксиомами контракта, а не отдельным SMT-доказательством.",
        "6a",
    ),
    proc(
        BuiltinProc::SleepMs,
        "sleep_ms",
        "sleep_ms(ms: Integer)",
        &[ParamTy::Int],
        None,
        "clock",
        &["ms >= 0"],
        "Ожидание заданного числа миллисекунд.",
        "",
        "6a",
    ),
    proc(
        BuiltinProc::RandomBounded,
        "random_bounded",
        "random_bounded(bound: Integer) -> Integer",
        &[ParamTy::Int],
        Some(ParamTy::Int),
        "random",
        &["bound > 0", "0 <= result < bound"],
        "Ограниченное случайное целое в [0, bound).",
        "Для воспроизводимости используется AXIOM_RANDOM_SEED.",
        "6a",
    ),
    proc(
        BuiltinProc::SchedulerNew,
        "scheduler_new",
        "scheduler_new() -> Integer",
        &[],
        Some(ParamTy::Int),
        "scheduler",
        &["result > 0"],
        "Создаёт детерминированный планировщик одноразовых таймеров.",
        "",
        "6a",
    ),
    proc(
        BuiltinProc::SchedulerSchedule,
        "scheduler_schedule",
        "scheduler_schedule(handle: Integer, event_id: Integer, due_ms: Integer, payload: Text) -> Bool",
        &[ParamTy::Int, ParamTy::Int, ParamTy::Int, ParamTy::Text],
        Some(ParamTy::Bool),
        "scheduler",
        &["handle > 0", "event_id > 0", "due_ms >= 0"],
        "Планирует событие; повторное планирование того же event_id возвращает false.",
        "",
        "6a",
    ),
    proc(
        BuiltinProc::SchedulerCancel,
        "scheduler_cancel",
        "scheduler_cancel(handle: Integer, event_id: Integer) -> Bool",
        &[ParamTy::Int, ParamTy::Int],
        Some(ParamTy::Bool),
        "scheduler",
        &["handle > 0", "event_id > 0"],
        "Снимает запланированное событие и сообщает, было ли оно запланировано.",
        "",
        "6a",
    ),
    proc(
        BuiltinProc::SchedulerNextDue,
        "scheduler_next_due",
        "scheduler_next_due(handle: Integer, now_ms: Integer) -> Option<Integer>",
        &[ParamTy::Int, ParamTy::Int],
        Some(ParamTy::OptionInt),
        "scheduler",
        &["handle > 0", "now_ms >= 0"],
        "Возвращает минимальный по (due_ms, event_id) идентификатор среди созревших событий.",
        "",
        "6a",
    ),
    proc(
        BuiltinProc::SchedulerTake,
        "scheduler_take",
        "scheduler_take(handle: Integer, event_id: Integer) -> Option<Text>",
        &[ParamTy::Int, ParamTy::Int],
        Some(ParamTy::OptionText),
        "scheduler",
        &["handle > 0", "event_id > 0"],
        "Извлекает payload события; отсутствующее событие даёт None.",
        "",
        "6a",
    ),
    proc(
        BuiltinProc::NetworkRequest,
        "network_request",
        "network_request(request: NetworkRequest) -> Result<HttpResponse, NetworkError>",
        &[ParamTy::NetworkRequest],
        Some(ParamTy::ResultHttpResponseNetworkError),
        "network",
        &[
            "request.method/request.url непусты, request.timeout_ms > 0 (инвариант NetworkRequest)",
            "Ok(response): 100 <= response.status <= 599",
            "непустой idempotency_key: повтор после Ok возвращает тот же ответ без нового запроса",
        ],
        "Один HTTP-запрос с ограничением времени; частичный отказ возвращается как Err(NetworkError).",
        "Транспорт — HTTP/1.1 без TLS; лимиты тела/заголовков — AXIOM_NETWORK_MAX_RESPONSE_BYTES/AXIOM_NETWORK_MAX_HEADERS, число попыток — AXIOM_NETWORK_MAX_REQUESTS.",
        "6c",
    ),
    proc(
        BuiltinProc::NetworkRetry,
        "network_retry",
        "network_retry(request: NetworkRequest, max_attempts: Integer) -> Result<HttpResponse, NetworkError>",
        &[ParamTy::NetworkRequest, ParamTy::Int],
        Some(ParamTy::ResultHttpResponseNetworkError),
        "network",
        &[
            "max_attempts >= 1",
            "length(request.idempotency_key) > 0",
            "повтор только для Timeout/Unavailable, не более max_attempts попыток",
        ],
        "Ограниченный повтор идемпотентного запроса: тот же idempotency_key, не более max_attempts попыток.",
        "Ok кэшируется по idempotency_key: повтор возвращает сохранённый ответ без новой попытки.",
        "6c",
    ),
    proc(
        BuiltinProc::ChannelNew,
        "channel_new",
        "channel_new() -> Channel<T>",
        &[],
        Some(ParamTy::ChannelAny),
        "async",
        &[],
        "Создаёт типизированный канал FIFO; элемент T задаётся контекстом типа.",
        "T-элемент глубоко копируется при передаче между задачами.",
        "6c",
    ),
    proc(
        BuiltinProc::ChannelSend,
        "channel_send",
        "channel_send(ch: Channel<T>, value: T)",
        &[ParamTy::ChannelAny, ParamTy::Int],
        None,
        "async",
        &[],
        "Отправляет значение в канал; буферизованные каналы не блокируют отправку.",
        "Отправка в закрытый канал — отказ среды исполнения (код 4).",
        "6c",
    ),
    proc(
        BuiltinProc::ChannelRecv,
        "channel_recv",
        "channel_recv(ch: Channel<T>) -> Option<T>",
        &[ParamTy::ChannelAny],
        Some(ParamTy::OptionText),
        "async",
        &[],
        "Ожидает значение из канала; None означает закрытый пустой канал или отмену задачи.",
        "Блокирующая точка кооперативного планировщика.",
        "6a",
    ),
    proc(
        BuiltinProc::ChannelTryRecv,
        "channel_try_recv",
        "channel_try_recv(ch: Channel<T>) -> Option<T>",
        &[ParamTy::ChannelAny],
        Some(ParamTy::OptionText),
        "async",
        &[],
        "Неблокирующее извлечение значения из канала; None если очередь пуста.",
        "Проверить закрытие канала можно через channel_is_closed.",
        "6c",
    ),
    proc(
        BuiltinProc::ChannelClose,
        "channel_close",
        "channel_close(ch: Channel<T>)",
        &[ParamTy::ChannelAny],
        None,
        "async",
        &[],
        "Закрывает канал; получатели дочитывают очередь и получают None.",
        "",
        "6c",
    ),
    proc(
        BuiltinProc::ChannelIsClosed,
        "channel_is_closed",
        "channel_is_closed(ch: Channel<T>) -> Bool",
        &[ParamTy::ChannelAny],
        Some(ParamTy::Bool),
        "async",
        &[],
        "Сообщает, закрыт ли канал.",
        "",
        "6c",
    ),
    proc(
        BuiltinProc::SelectRecv,
        "select_recv",
        "select_recv(channels: List<Channel<T>>, timeout_ms: Integer) -> Option<T>",
        &[ParamTy::ListChannelAny, ParamTy::Int],
        Some(ParamTy::OptionText),
        "async",
        &["timeout_ms >= -1; -1 ждёт без тайм-аута"],
        "Ждёт первое значение из любого канала списка в порядке индексов; None при тайм-ауте или когда все каналы закрыты.",
        "Тайм-аут не отменяет другие задачи.",
        "6c",
    ),
    proc(
        BuiltinProc::Await,
        "await",
        "await(task: Task<T>) -> Option<T>",
        &[ParamTy::TaskAny],
        Some(ParamTy::OptionText),
        "async",
        &[],
        "Ожидает завершения задачи; Some(result) или None для отменённой задачи.",
        "Освобождает ресурсы задачи; повторный await того же handle — отказ среды исполнения.",
        "6c",
    ),
    proc(
        BuiltinProc::AwaitTimeout,
        "await_timeout",
        "await_timeout(task: Task<T>, timeout_ms: Integer) -> Option<T>",
        &[ParamTy::TaskAny, ParamTy::Int],
        Some(ParamTy::OptionText),
        "async",
        &["timeout_ms >= -1; -1 ждёт без тайм-аута"],
        "Ожидает завершения задачи с тайм-аутом; None при тайм-ауте или отменённой задаче.",
        "Тайм-аут не отменяет задачу и не освобождает её handle.",
        "6c",
    ),
    proc(
        BuiltinProc::Cancel,
        "cancel",
        "cancel(task: Task<T>)",
        &[ParamTy::TaskAny],
        None,
        "async",
        &[],
        "Запрашивает кооперативную отмену задачи и всех её дочерних задач.",
        "Идемпотентна; задача завершается на ближайшей точке приостановки или проверки отмены.",
        "6c",
    ),
    proc(
        BuiltinProc::TaskCancelled,
        "task_cancelled",
        "task_cancelled() -> Bool",
        &[],
        Some(ParamTy::Bool),
        "async",
        &[],
        "Сообщает, запрошена ли отмена текущей задачи.",
        "",
        "6c",
    ),
];

pub(super) struct EffectSpec {
    pub name: &'static str,
    pub ops: &'static [&'static str],
    pub contracts: &'static [&'static str],
    pub docs: &'static str,
    pub limits: &'static str,
    pub since: &'static str,
}

pub(super) const EFFECTS: &[EffectSpec] = &[
    EffectSpec {
        name: "console",
        ops: &[
            "read_line",
            "print",
            "println",
            "println_int",
            "println_bool",
        ],
        contracts: &["read_line() -> Option<Text>: None означает конец ввода"],
        docs: "Стандартный ввод и вывод.",
        limits: "Ошибка ввода-вывода завершает программу кодом 4.",
        since: "6a",
    },
    EffectSpec {
        name: "file",
        ops: &["read_file", "write_file"],
        contracts: &["read_file(path) -> Text", "write_file(path, text)"],
        docs: "Чтение и запись файлов UTF-8.",
        limits: "Ошибка файловой системы завершает программу кодом 4.",
        since: "6a",
    },
    EffectSpec {
        name: "clock",
        ops: &["now_ms", "sleep_ms"],
        contracts: &["now_ms() >= 0", "sleep_ms(ms): ms >= 0"],
        docs: "Монотонные часы и ожидание.",
        limits: "Монотонность последовательных вызовов проверяется рантайм-тестами.",
        since: "6a",
    },
    EffectSpec {
        name: "random",
        ops: &["random_bounded"],
        contracts: &[
            "random_bounded(bound): bound > 0",
            "0 <= random_bounded(bound) < bound",
        ],
        docs: "Ограниченное детерминированное псевдослучайное целое.",
        limits: "Seed задаётся AXIOM_RANDOM_SEED.",
        since: "6a",
    },
    EffectSpec {
        name: "scheduler",
        ops: &[
            "scheduler_new",
            "scheduler_schedule",
            "scheduler_cancel",
            "scheduler_next_due",
            "scheduler_take",
        ],
        contracts: &[
            "scheduler_new() > 0",
            "scheduler_schedule(handle, event_id, due_ms, payload): handle > 0, event_id > 0, due_ms >= 0",
            "scheduler_cancel/take(handle, event_id): handle > 0, event_id > 0",
            "scheduler_next_due(handle, now_ms): handle > 0, now_ms >= 0",
        ],
        docs: "Детерминированный планировщик одноразовых таймеров с явным временем.",
        limits: "Порядок событий — по (due_ms, event_id).",
        since: "6a",
    },
    EffectSpec {
        name: "async",
        ops: &[
            "channel_new",
            "channel_send",
            "channel_recv",
            "channel_try_recv",
            "channel_close",
            "channel_is_closed",
            "select_recv",
            "await",
            "await_timeout",
            "cancel",
            "task_cancelled",
        ],
        contracts: &[
            "select_recv/await_timeout: timeout_ms >= -1",
            "channel_recv/await возвращают None при закрытии канала или отмене задачи",
        ],
        docs: "Кооперативные задачи, типизированные каналы, ожидание и отмена.",
        limits: "Детерминированный однопоточный планировщик: в каждый момент выполняется одна задача; переключение — в точках приостановки. Отмена кооперативная.",
        since: "6c",
    },
    EffectSpec {
        name: "network",
        ops: &["network_request", "network_retry"],
        contracts: &[
            "network_request(request): request — валидный NetworkRequest (непустые method/url, timeout_ms > 0)",
            "network_retry(request, max_attempts): max_attempts >= 1, length(request.idempotency_key) > 0",
            "Ok(response): 100 <= response.status <= 599",
        ],
        docs: "Типизированные сетевые запросы: ответ либо частичный отказ (Timeout/Unavailable/Protocol/LimitExceeded), ограниченные повторы и идемпотентность по ключу.",
        limits: "HTTP/1.1 без TLS; лимиты времени задаёт timeout_ms, размер ответа/заголовков/число запросов — AXIOM_NETWORK_MAX_RESPONSE_BYTES/AXIOM_NETWORK_MAX_HEADERS/AXIOM_NETWORK_MAX_REQUESTS.",
        since: "6c",
    },
    EffectSpec {
        name: "store",
        ops: &[],
        contracts: &[],
        docs: "Внешние операции хранилища через extern proc.",
        limits: "Интерфейс задаётся объявлением extern proc в программе; транспорт — AXIOM_EFFECT_HOST.",
        since: "6a",
    },
    EffectSpec {
        name: "events",
        ops: &[],
        contracts: &[],
        docs: "Внешние операции событий через extern proc.",
        limits: "Интерфейс задаётся объявлением extern proc в программе; транспорт — AXIOM_EFFECT_HOST.",
        since: "6a",
    },
    EffectSpec {
        name: "http",
        ops: &[],
        contracts: &[],
        docs: "Внешние HTTP-операции через extern proc.",
        limits: "Интерфейс задаётся объявлением extern proc в программе; транспорт — AXIOM_EFFECT_HOST.",
        since: "6a",
    },
];

pub(super) struct BuiltinType {
    pub name: &'static str,
    pub syntax: &'static str,
    pub docs: &'static str,
    pub limits: &'static str,
    pub since: &'static str,
}

pub(super) const TYPES: &[BuiltinType] = &[
    BuiltinType {
        name: "Integer",
        syntax: "Integer | Integer[lo..hi]",
        docs: "Точное целое произвольной разрядности; диапазон с включёнными границами.",
        limits: "Арифметика точная; деление на ноль — недопустимое вычисление.",
        since: "0.2",
    },
    BuiltinType {
        name: "Bool",
        syntax: "Bool",
        docs: "Логическое значение true/false.",
        limits: "",
        since: "0.2",
    },
    BuiltinType {
        name: "Text",
        syntax: "Text",
        docs: "Текст UTF-8; длина и индексы в символах Unicode.",
        limits: "Равенство поддерживается для Text.",
        since: "6a",
    },
    BuiltinType {
        name: "String",
        syntax: "String = Text",
        docs: "Синоним Text.",
        limits: "",
        since: "6a",
    },
    BuiltinType {
        name: "Bytes",
        syntax: "Bytes",
        docs: "Бинарная последовательность байтов; length, slice и concat работают по байтам.",
        limits: "Поддерживаются равенство ==/!= и побайтовое сравнение порядка <, <=, >, >=. На JSON-границе сервисов кодируется base64-строкой.",
        since: "6a.2",
    },
    BuiltinType {
        name: "Array",
        syntax: "Array<T>",
        docs: "Изменяемый массив фиксированной длины; индексация требует доказанных границ.",
        limits: "Элементом не может быть Slice.",
        since: "4",
    },
    BuiltinType {
        name: "Slice",
        syntax: "Slice<T>",
        docs: "Срез массива; в текущем рантайме неизменяемый снимок элементов.",
        limits: "Элементом не может быть Slice.",
        since: "4",
    },
    BuiltinType {
        name: "Option",
        syntax: "Option<T>",
        docs: "Вариант Some(x) или None.",
        limits: "",
        since: "6a",
    },
    BuiltinType {
        name: "Result",
        syntax: "Result<T, E>",
        docs: "Вариант Ok(x) или Err(e).",
        limits: "",
        since: "6a",
    },
    BuiltinType {
        name: "List",
        syntax: "List<T>",
        docs: "Неизменяемая последовательность; доступ по индексу с доказанной границей.",
        limits: "Поддерживаются структурное равенство ==/!= и лексикографическое сравнение <, <=, >, >=.",
        since: "6a.2",
    },
    BuiltinType {
        name: "Map",
        syntax: "Map<K, V>",
        docs: "Неизменяемое отображение ключей в значения.",
        limits: "Ключ — Bool, Integer, Text или структурный тип без Array/Slice; поддерживаются структурное равенство ==/!= и каноническое сравнение <, <=, >, >= (по отсортированным парам ключ-значение).",
        since: "6a.2",
    },
    BuiltinType {
        name: "Set",
        syntax: "Set<T>",
        docs: "Неизменяемое множество уникальных значений.",
        limits: "Элемент только Bool, Integer или Text; поддерживаются экстенсиональное равенство ==/!= (без учёта порядка вставки) и сравнение <, <=, >, >= по отсортированным элементам; пустое множество наименьшее.",
        since: "6a.2",
    },
    BuiltinType {
        name: "Json",
        syntax: "Json ::= Null | Bool(Bool) | Int(Integer) | Text(Text) | Array(List<Json>) | Object(Map<Text, Json>) | Decimal(Text)",
        docs: "Встроенное перечисление JSON-значений; Decimal хранит канонический десятичный текст (дробные числа и экспонента из json_parse/json_decimal).",
        limits: "Decimal(Text) должен быть корректным JSON-номером; json_encode нормализует и проверяет его. Поддерживаются структурное равенство ==/!= и сравнение по порядку вариантов Null < Bool < Int < Text < Array < Object < Decimal.",
        since: "6a.2",
    },
    BuiltinType {
        name: "HttpRequest",
        syntax: "HttpRequest { method: Text, path: Text, query: Text, headers: Map<Text, Text>, body: Bytes }",
        docs: "Встроенная запись HTTP-запроса с инвариантом непустых method и path.",
        limits: "Тело — байты; HTTP wire-формат разбирают http_parse_request/http_format_request.",
        since: "6a.2",
    },
    BuiltinType {
        name: "HttpResponse",
        syntax: "HttpResponse { status: Integer, headers: Map<Text, Text>, body: Bytes }",
        docs: "Встроенная запись HTTP-ответа с инвариантом 100 <= status <= 599.",
        limits: "Тело — байты; HTTP wire-формат разбирают http_parse_response/http_format_response.",
        since: "6a.2",
    },
    BuiltinType {
        name: "Url",
        syntax: "Url { scheme: Text, host: Text, port: Integer, path: Text, query: Text, fragment: Text }",
        docs: "Встроенная запись разобранного абсолютного URL; port == 0 означает отсутствие порта, query и fragment без ведущих ? и #.",
        limits: "Создаётся url_parse; лимит 4096 байт, userinfo не поддерживается.",
        since: "6a.2",
    },
    BuiltinType {
        name: "Url",
        syntax: "Url { scheme: Text, host: Text, port: Integer, path: Text, query: Text, fragment: Text }",
        docs: "Встроенная запись разобранного абсолютного URL.",
        limits: "userinfo не поддерживается; port = 0 означает отсутствие порта.",
        since: "6a.2",
    },
    BuiltinType {
        name: "Task",
        syntax: "Task<T>",
        docs: "Дескриптор задачи, возвращающей T; создаётся оператором spawn.",
        limits: "Дескриптор действителен внутри создавшей его области; нельзя сравнивать через == и возвращать из области.",
        since: "6c",
    },
    BuiltinType {
        name: "Channel",
        syntax: "Channel<T>",
        docs: "Дескриптор типизированного FIFO-канала значений T.",
        limits: "Значения копируются в хранилище канала и из него; нельзя сравнивать через ==.",
        since: "6c",
    },
];

pub(super) fn builtin_json_enum() -> EnumDecl {
    let json = Ty::Enum("Json".into());
    EnumDecl {
        name: "Json".into(),
        variants: vec![
            ("Null".into(), vec![]),
            ("Bool".into(), vec![Ty::Bool]),
            ("Int".into(), vec![Ty::Int(None, None)]),
            ("Text".into(), vec![Ty::Text]),
            ("Array".into(), vec![Ty::List(Box::new(json.clone()))]),
            (
                "Object".into(),
                vec![Ty::Map(Box::new(Ty::Text), Box::new(json.clone()))],
            ),
            ("Decimal".into(), vec![Ty::Text]),
        ],
        loc: Box::new(Loc::default()),
    }
}

pub(super) fn builtin_records() -> Vec<RecordDecl> {
    vec![
        RecordDecl {
            name: "HttpRequest".into(),
            fields: vec![
                ("method".into(), Ty::Text),
                ("path".into(), Ty::Text),
                ("query".into(), Ty::Text),
                (
                    "headers".into(),
                    Ty::Map(Box::new(Ty::Text), Box::new(Ty::Text)),
                ),
                ("body".into(), Ty::Bytes),
            ],
            invariants: vec![e(
                "and",
                vec![
                    bin(">", e("@length", vec![leaf("method")]), leaf("0")),
                    bin(">", e("@length", vec![leaf("path")]), leaf("0")),
                ],
            )],
            loc: Box::new(Loc::default()),
        },
        RecordDecl {
            name: "HttpResponse".into(),
            fields: vec![
                ("status".into(), Ty::Int(None, None)),
                (
                    "headers".into(),
                    Ty::Map(Box::new(Ty::Text), Box::new(Ty::Text)),
                ),
                ("body".into(), Ty::Bytes),
            ],
            invariants: vec![e(
                "and",
                vec![
                    bin(">=", leaf("status"), leaf("100")),
                    bin("<=", leaf("status"), leaf("599")),
                ],
            )],
            loc: Box::new(Loc::default()),
        },
        RecordDecl {
            name: "NetworkRequest".into(),
            fields: vec![
                ("method".into(), Ty::Text),
                ("url".into(), Ty::Text),
                (
                    "headers".into(),
                    Ty::Map(Box::new(Ty::Text), Box::new(Ty::Text)),
                ),
                ("body".into(), Ty::Text),
                ("timeout_ms".into(), Ty::Int(None, None)),
                ("idempotency_key".into(), Ty::Text),
            ],
            invariants: vec![e(
                "and",
                vec![
                    bin(">", e("@length", vec![leaf("method")]), leaf("0")),
                    bin(">", e("@length", vec![leaf("url")]), leaf("0")),
                    bin(">", leaf("timeout_ms"), leaf("0")),
                ],
            )],
            loc: Box::new(Loc::default()),
        },
        RecordDecl {
            name: "HostResponse".into(),
            fields: vec![
                ("op".into(), Ty::Text),
                ("outcome".into(), Ty::Enum("HostOutcome".into())),
            ],
            invariants: vec![],
            loc: Box::new(Loc::default()),
        },
        RecordDecl {
            name: "HostCall".into(),
            fields: vec![
                ("op".into(), Ty::Text),
                ("args".into(), Ty::List(Box::new(Ty::Text))),
                ("outcome".into(), Ty::Text),
            ],
            invariants: vec![],
            loc: Box::new(Loc::default()),
        },
        RecordDecl {
            name: "Url".into(),
            fields: vec![
                ("scheme".into(), Ty::Text),
                ("host".into(), Ty::Text),
                ("port".into(), Ty::Int(None, None)),
                ("path".into(), Ty::Text),
                ("query".into(), Ty::Text),
                ("fragment".into(), Ty::Text),
            ],
            invariants: vec![],
            loc: Box::new(Loc::default()),
        },
    ]
}

pub(super) fn builtin_host_outcome_enum() -> EnumDecl {
    EnumDecl {
        name: "HostOutcome".into(),
        variants: vec![
            ("Ok".into(), vec![Ty::Enum("Json".into())]),
            ("Err".into(), vec![Ty::Text]),
            ("IoError".into(), vec![]),
        ],
        loc: Box::new(Loc::default()),
    }
}

pub(super) fn builtin_network_error_enum() -> EnumDecl {
    EnumDecl {
        name: "NetworkError".into(),
        variants: vec![
            ("Timeout".into(), vec![]),
            ("Unavailable".into(), vec![]),
            ("Protocol".into(), vec![Ty::Text]),
            ("LimitExceeded".into(), vec![]),
        ],
        loc: Box::new(Loc::default()),
    }
}

pub(super) fn builtin_enums() -> Vec<EnumDecl> {
    vec![
        builtin_json_enum(),
        builtin_host_outcome_enum(),
        builtin_network_error_enum(),
    ]
}

pub(super) fn find_builtin_enum(name: &str) -> Option<EnumDecl> {
    builtin_enums().into_iter().find(|e| e.name == name)
}

pub(super) fn builtin_records_map() -> Map<String, RecordDecl> {
    builtin_records()
        .into_iter()
        .map(|r| (r.name.clone(), r))
        .collect()
}

pub(super) fn builtin_enums_map(module: &Module) -> Map<String, EnumDecl> {
    let mut map: Map<String, EnumDecl> = module
        .enums
        .iter()
        .map(|e| (e.name.clone(), e.clone()))
        .collect();
    map.entry("Json".into()).or_insert_with(builtin_json_enum);
    map.entry("HostOutcome".into())
        .or_insert_with(builtin_host_outcome_enum);
    map.entry("NetworkError".into())
        .or_insert_with(builtin_network_error_enum);
    map
}

pub(super) struct Keyword {
    pub name: &'static str,
    pub docs: &'static str,
}

/// Reserved words accepted by the lexer and rejected as declaration names.
/// The parser consults this table directly so the guide cannot drift from it.
pub(super) const KEYWORDS: &[Keyword] = &[
    Keyword {
        name: "fn",
        docs: "Чистая функция.",
    },
    Keyword {
        name: "proc",
        docs: "Процедура с блоком операторов.",
    },
    Keyword {
        name: "type",
        docs: "Псевдоним доменного типа.",
    },
    Keyword {
        name: "entry",
        docs: "Точка входа программы.",
    },
    Keyword {
        name: "extern",
        docs: "Объявление внешней процедуры.",
    },
    Keyword {
        name: "Array",
        docs: "Изменяемый массив фиксированной длины.",
    },
    Keyword {
        name: "Integer",
        docs: "Точное целое.",
    },
    Keyword {
        name: "Bool",
        docs: "Логическое значение.",
    },
    Keyword {
        name: "Text",
        docs: "Текст UTF-8.",
    },
    Keyword {
        name: "String",
        docs: "Синоним Text.",
    },
    Keyword {
        name: "Bytes",
        docs: "Бинарная последовательность байтов.",
    },
    Keyword {
        name: "Slice",
        docs: "Снимок элементов массива.",
    },
    Keyword {
        name: "Option",
        docs: "Some(x) или None.",
    },
    Keyword {
        name: "Result",
        docs: "Ok(x) или Err(e).",
    },
    Keyword {
        name: "true",
        docs: "Истина.",
    },
    Keyword {
        name: "false",
        docs: "Ложь.",
    },
    Keyword {
        name: "if",
        docs: "Ветвление-выражение.",
    },
    Keyword {
        name: "then",
        docs: "Ветвь if.",
    },
    Keyword {
        name: "else",
        docs: "Альтернативная ветвь if.",
    },
    Keyword {
        name: "not",
        docs: "Отрицание.",
    },
    Keyword {
        name: "and",
        docs: "Конъюнкция с коротким замыканием.",
    },
    Keyword {
        name: "or",
        docs: "Дизъюнкция с коротким замыканием.",
    },
    Keyword {
        name: "in",
        docs: "Проверка принадлежности конечному множеству.",
    },
    Keyword {
        name: "result",
        docs: "Результат вызова в постусловии.",
    },
    Keyword {
        name: "require",
        docs: "Предусловие.",
    },
    Keyword {
        name: "requires",
        docs: "Синоним require.",
    },
    Keyword {
        name: "ensure",
        docs: "Постусловие.",
    },
    Keyword {
        name: "ensures",
        docs: "Синоним ensure.",
    },
    Keyword {
        name: "var",
        docs: "Изменяемая локальная переменная.",
    },
    Keyword {
        name: "let",
        docs: "Неизменяемая локальная привязка.",
    },
    Keyword {
        name: "while",
        docs: "Цикл с инвариантами.",
    },
    Keyword {
        name: "invariant",
        docs: "Инвариант записи или цикла.",
    },
    Keyword {
        name: "decreases",
        docs: "Мера завершения.",
    },
    Keyword {
        name: "assert",
        docs: "Утверждение процедуры.",
    },
    Keyword {
        name: "return",
        docs: "Возврат из процедуры.",
    },
    Keyword {
        name: "reads",
        docs: "Множество чтения процедуры.",
    },
    Keyword {
        name: "modifies",
        docs: "Множество изменения процедуры.",
    },
    Keyword {
        name: "effects",
        docs: "Список эффектов процедуры.",
    },
    Keyword {
        name: "forall",
        docs: "Квантор всеобщности.",
    },
    Keyword {
        name: "exists",
        docs: "Квантор существования.",
    },
    Keyword {
        name: "old",
        docs: "Значение до вызова или итерации.",
    },
    Keyword {
        name: "length",
        docs: "Встроенная длина.",
    },
    Keyword {
        name: "call",
        docs: "Вызов процедуры.",
    },
    Keyword {
        name: "break",
        docs: "Выход из цикла.",
    },
    Keyword {
        name: "continue",
        docs: "Переход к следующей итерации.",
    },
    Keyword {
        name: "record",
        docs: "Запись.",
    },
    Keyword {
        name: "enum",
        docs: "Перечисление.",
    },
    Keyword {
        name: "match",
        docs: "Сопоставление с образцом.",
    },
    Keyword {
        name: "import",
        docs: "Импорт модуля.",
    },
    Keyword {
        name: "as",
        docs: "Псевдоним импорта.",
    },
    Keyword {
        name: "const",
        docs: "Именованная константа.",
    },
    Keyword {
        name: "test",
        docs: "Декларация теста с эффектами и блоком утверждений.",
    },
    Keyword {
        name: "provide",
        docs: "Привязка провайдеров эффектов внутри теста.",
    },
    Keyword {
        name: "concurrent",
        docs: "Проверяемый конкурентный контракт: действия задач, инварианты, линейность и liveness.",
    },
    Keyword {
        name: "spawn",
        docs: "Запуск задачи-процедуры в структурированной области.",
    },
];

pub(super) fn is_reserved_word(name: &str) -> bool {
    KEYWORDS.iter().any(|keyword| keyword.name == name)
}

pub(super) fn find_builtin(name: &str) -> Option<&'static Builtin> {
    BUILTINS.iter().find(|b| b.name == name)
}

pub(super) fn is_builtin_function(name: &str) -> bool {
    find_builtin(name).is_some_and(|b| b.kind != BuiltinKind::Proc)
}

#[allow(dead_code)]
pub(super) fn is_builtin_proc(name: &str) -> bool {
    find_builtin(name).is_some_and(|b| b.kind == BuiltinKind::Proc)
}

pub(super) fn builtin_fn_id(name: &str) -> Option<BuiltinFn> {
    find_builtin(name).and_then(|b| b.fn_id)
}

pub(super) fn builtin_proc_id(name: &str) -> Option<BuiltinProc> {
    find_builtin(name).and_then(|b| b.proc_id)
}

pub(super) fn is_data_builtin_op(op: &str) -> bool {
    matches!(
        op.strip_prefix('@').and_then(builtin_fn_id),
        Some(
            BuiltinFn::TextIndexOf
                | BuiltinFn::EndsWith
                | BuiltinFn::Split
                | BuiltinFn::Join
                | BuiltinFn::ListEmpty
                | BuiltinFn::ListSingleton
                | BuiltinFn::ListPrepend
                | BuiltinFn::ListAppend
                | BuiltinFn::ListHead
                | BuiltinFn::ListTail
                | BuiltinFn::ListReverse
                | BuiltinFn::ListSlice
                | BuiltinFn::ListContains
                | BuiltinFn::ListIndexOf
                | BuiltinFn::ListInsert
                | BuiltinFn::ListRemove
                | BuiltinFn::ListSort
                | BuiltinFn::ArrayToList
                | BuiltinFn::ListToArray
                | BuiltinFn::MapEmpty
                | BuiltinFn::MapPut
                | BuiltinFn::MapGet
                | BuiltinFn::MapContains
                | BuiltinFn::MapSize
                | BuiltinFn::MapRemove
                | BuiltinFn::MapKeys
                | BuiltinFn::MapValues
                | BuiltinFn::MapMerge
                | BuiltinFn::SetEmpty
                | BuiltinFn::SetInsert
                | BuiltinFn::SetRemove
                | BuiltinFn::SetContains
                | BuiltinFn::SetSize
                | BuiltinFn::JsonParse
                | BuiltinFn::JsonEncode
                | BuiltinFn::JsonDecimal
                | BuiltinFn::JsonDecimalText
                | BuiltinFn::TextToBytes
                | BuiltinFn::BytesToText
                | BuiltinFn::BytesToHex
                | BuiltinFn::BytesFromHex
                | BuiltinFn::BytesToBase64
                | BuiltinFn::BytesFromBase64
                | BuiltinFn::PercentEncode
                | BuiltinFn::PercentDecode
                | BuiltinFn::UrlParse
                | BuiltinFn::UrlFormat
                | BuiltinFn::UrlParseQuery
                | BuiltinFn::UrlFormatQuery
                | BuiltinFn::HttpParseRequest
                | BuiltinFn::HttpFormatRequest
                | BuiltinFn::HttpParseResponse
                | BuiltinFn::HttpFormatResponse
                | BuiltinFn::HttpHeaderGet
                | BuiltinFn::HttpHeaderPut
                | BuiltinFn::HttpHeaderRemove
        )
    )
}

pub(super) fn builtin_proc(name: &str) -> Option<(Vec<Ty>, Option<Ty>, Option<&'static str>)> {
    let b = find_builtin(name)?;
    let sig = b.proc_sig?;
    let params = sig.params.iter().map(|p| p.ty()).collect();
    let out = sig.result.map(ParamTy::ty);
    Some((params, out, b.effect))
}

pub(super) fn find_effect(name: &str) -> Option<&'static EffectSpec> {
    EFFECTS.iter().find(|e| e.name == name)
}

pub(super) fn is_known_effect(name: &str) -> bool {
    find_effect(name).is_some()
}

pub(super) fn find_type(name: &str) -> Option<&'static BuiltinType> {
    TYPES.iter().find(|t| t.name == name)
}

pub(super) fn format_ty(ty: &Ty) -> String {
    match ty {
        Ty::Bool => "Bool".into(),
        Ty::Int(None, None) => "Integer".into(),
        Ty::Int(lo, hi) => format!(
            "Integer[{}..{}]",
            lo.as_ref().map(ToString::to_string).unwrap_or_default(),
            hi.as_ref().map(ToString::to_string).unwrap_or_default()
        ),
        Ty::Text => "Text".into(),
        Ty::Bytes => "Bytes".into(),
        Ty::Array(inner) => format!("Array<{}>", format_ty(inner)),
        Ty::Slice(inner) => format!("Slice<{}>", format_ty(inner)),
        Ty::Record(name) => name.clone(),
        Ty::Enum(name) => name.clone(),
        Ty::Option(inner) => format!("Option<{}>", format_ty(inner)),
        Ty::Result(ok, err) => format!("Result<{}, {}>", format_ty(ok), format_ty(err)),
        Ty::List(inner) => format!("List<{}>", format_ty(inner)),
        Ty::Map(key, value) => format!("Map<{}, {}>", format_ty(key), format_ty(value)),
        Ty::Set(inner) => format!("Set<{}>", format_ty(inner)),
        Ty::Task(inner) => format!("Task<{}>", format_ty(inner)),
        Ty::Channel(inner) => format!("Channel<{}>", format_ty(inner)),
        Ty::View(inner) => format!("view {}", format_ty(inner)),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeSet;

    #[test]
    fn builtin_names_are_unique_and_complete() {
        let mut names = BTreeSet::new();
        for b in BUILTINS {
            assert!(names.insert(b.name), "duplicate builtin {}", b.name);
        }
        let expected = [
            "old",
            "length",
            "slice",
            "starts_with",
            "concat",
            "trim",
            "int_to_text",
            "parse_int",
            "parse_bool",
            "ends_with",
            "text_index_of",
            "split",
            "join",
            "list_empty",
            "list_singleton",
            "list_prepend",
            "list_append",
            "list_head",
            "list_tail",
            "list_reverse",
            "list_slice",
            "list_contains",
            "list_index_of",
            "list_insert",
            "list_remove",
            "list_sort",
            "array_to_list",
            "list_to_array",
            "map_empty",
            "map_put",
            "map_get",
            "map_contains",
            "map_size",
            "map_remove",
            "map_keys",
            "map_values",
            "map_merge",
            "set_empty",
            "set_insert",
            "set_remove",
            "set_contains",
            "set_size",
            "json_parse",
            "json_encode",
            "json_decimal",
            "json_decimal_text",
            "text_to_bytes",
            "bytes_to_text",
            "bytes_to_hex",
            "bytes_from_hex",
            "bytes_to_base64",
            "bytes_from_base64",
            "percent_encode",
            "percent_decode",
            "url_parse",
            "url_format",
            "url_parse_query",
            "url_format_query",
            "http_parse_request",
            "http_format_request",
            "http_parse_response",
            "http_format_response",
            "http_header_get",
            "http_header_put",
            "http_header_remove",
            "read_line",
            "print",
            "println",
            "println_int",
            "println_bool",
            "read_file",
            "write_file",
            "now_ms",
            "sleep_ms",
            "random_bounded",
            "scheduler_new",
            "scheduler_schedule",
            "scheduler_cancel",
            "scheduler_next_due",
            "scheduler_take",
            "network_request",
            "network_retry",
            "channel_new",
            "channel_send",
            "channel_recv",
            "channel_try_recv",
            "channel_close",
            "channel_is_closed",
            "select_recv",
            "await",
            "await_timeout",
            "cancel",
            "task_cancelled",
        ];
        for name in expected {
            assert!(names.contains(name), "missing builtin {name}");
        }
        for name in &names {
            assert!(is_builtin_function(name) || is_builtin_proc(name));
            if is_builtin_proc(name) {
                let builtin = find_builtin(name).unwrap();
                assert!(builtin.proc_sig.is_some());
                assert!(builtin.proc_id.is_some());
                assert!(builtin.fn_id.is_none());
            } else {
                let builtin = find_builtin(name).unwrap();
                assert!(builtin.fn_id.is_some());
                assert!(builtin.proc_id.is_none());
            }
        }
        let mut fn_ids = BTreeSet::new();
        let mut proc_ids = BTreeSet::new();
        for b in BUILTINS {
            if let Some(id) = b.fn_id {
                assert!(fn_ids.insert(id), "duplicate fn id for {}", b.name);
            }
            if let Some(id) = b.proc_id {
                assert!(proc_ids.insert(id), "duplicate proc id for {}", b.name);
            }
        }
        assert_eq!(fn_ids.len(), 66);
        assert_eq!(proc_ids.len(), 28);
        assert_eq!(builtin_fn_id("length"), Some(BuiltinFn::Length));
        assert_eq!(builtin_proc_id("read_file"), Some(BuiltinProc::ReadFile));
        assert!(is_data_builtin_op("@split"));
        assert!(!is_data_builtin_op("@length"));
        assert!(!is_data_builtin_op("@old"));
        assert!(!is_data_builtin_op("@not_a_builtin"));
    }

    #[test]
    fn effects_and_ops_are_consistent() {
        let mut effects = BTreeSet::new();
        for spec in EFFECTS {
            assert!(effects.insert(spec.name), "duplicate effect {}", spec.name);
            for op in spec.ops {
                let b = find_builtin(op).unwrap_or_else(|| panic!("missing op {op}"));
                assert_eq!(b.effect, Some(spec.name), "effect mismatch for {op}");
            }
        }
        for b in BUILTINS {
            if let Some(effect) = b.effect {
                let spec = find_effect(effect).unwrap_or_else(|| panic!("unknown {effect}"));
                assert!(
                    spec.ops.contains(&b.name),
                    "op {} not in effect {effect}",
                    b.name
                );
            }
        }
        for required in [
            "console",
            "file",
            "clock",
            "random",
            "network",
            "store",
            "events",
            "http",
            "scheduler",
        ] {
            assert!(effects.contains(required), "missing effect {required}");
        }
    }

    #[test]
    fn proc_signatures_match_registry() {
        for b in BUILTINS {
            if let Some(sig) = b.proc_sig {
                let (params, out, effect) = builtin_proc(b.name).unwrap();
                assert_eq!(params.len(), sig.params.len());
                assert_eq!(out.is_some(), sig.result.is_some());
                assert_eq!(effect, b.effect);
            }
        }
    }
}
