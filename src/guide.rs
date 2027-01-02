//! Compiler-generated agent reference and `axiom guide` topics.
//!
//! Every builtin signature, type, effect and keyword is read from the same
//! tables that the parser and type checker use. The markdown document is
//! deterministic and checked byte-for-byte by `axiom guide --check`.
use super::*;
use crate::outcome::json_string;
use crate::registry::{self, Builtin, BuiltinKind};
use std::fmt::Write as _;
use std::io::Write as _;

pub(super) const SCHEMA: &str = "axiom.agent-reference.v1";
pub(super) const TOPICS: &[(&str, &str)] = &[
    ("syntax", "Синтаксис: пиши / не пиши"),
    ("types", "Типы и домены"),
    ("contracts", "Контракты и обязательства"),
    ("effects", "Эффекты, entry и коды выхода"),
    ("modules", "Модули, import и const"),
    ("builtins", "Встроенные функции и точные сигнатуры"),
    ("limits", "Ограничения среза и границы доверия"),
];

struct ToolError {
    code: i32,
    diagnostic: Diagnostic,
}

impl ToolError {
    fn usage(message: impl Into<String>) -> Self {
        Self {
            code: 2,
            diagnostic: Diagnostic::new(Kind::InvalidInput, message),
        }
    }
    fn not_found(message: impl Into<String>) -> Self {
        Self {
            code: 1,
            diagnostic: Diagnostic::new(Kind::InvalidInput, message),
        }
    }
    fn input(message: impl Into<String>) -> Self {
        Self {
            code: 2,
            diagnostic: Diagnostic::new(Kind::InvalidInput, message),
        }
    }
}

pub(super) fn main(args: Vec<String>) -> i32 {
    let json = super::args_format_json(&args);
    match run(&args) {
        Ok(()) => 0,
        Err(error) => {
            if json {
                super::write_stdout_json(&outcome::document("rejected", &[error.diagnostic], None));
            } else {
                eprintln!("error: {}", error.diagnostic);
            }
            error.code
        }
    }
}

fn md_cell(text: &str) -> String {
    text.replace('|', "\\|").replace('\n', " ")
}

fn one_list(items: &[&str]) -> String {
    if items.is_empty() {
        "—".into()
    } else {
        items
            .iter()
            .map(|item| format!("`{item}`"))
            .collect::<Vec<_>>()
            .join(", ")
    }
}

fn section_syntax() -> String {
    let mut out = String::new();
    out.push_str("## 1. Синтаксис: пиши / не пиши\n\n");
    out.push_str("| Пиши (AxiomForge) | Не пиши (привычный синтаксис) | Зачем |\n");
    out.push_str("| --- | --- | --- |\n");
    out.push_str("| `entry fn f(x: Integer) -> Integer` + `ensure ...` + `body expr` | `fn main() { return ...; }` | Точка входа объявляется `entry`; чистая функция состоит из выражения `body`. |\n");
    out.push_str("| `fn` — чистая функция; `proc` — процедура с блоком и эффектами | `def` / `function` со скрытыми эффектами | Вердикт и эффекты проверяются явно. |\n");
    out.push_str("| `require ...`, `ensure ...`, `invariant ...` | `// @param`, `assert` вместо контракта | Контракт доказывается SMT, а не комментируется. |\n");
    out.push_str("| `let x: T = expr;` — неизменяемая; `var x: T := expr;` — изменяемая | `let mut x`, вывод типа без типа | Тип объявляется явно; изменяемость различается `let`/`var`. |\n");
    out.push_str("| `x := expr;` — присваивание; `==` — сравнение | `=` для сравнения или присваивания | `:=` меняет только `var`. |\n");
    out.push_str("| `if c then a else b` — выражение | тернарный `c ? a : b` | `if` возвращает значение. |\n");
    out.push_str("| `match x { Some(v) => ..., None => ... }` | неполный `switch`, `?:` на `Option` | `match` исчерпывающий. |\n");
    out.push_str("| `Integer`, `Integer[lo..hi]`, `Bool`, `Text`, `Bytes`, `Array<T>`, `List<T>`, `Map<K,V>`, `Set<T>` | `i32`, `u64`, `String`, `Vec<T>`, `HashSet<T>` | Целые точные; домены с включёнными границами. |\n");
    out.push_str("| `proc p(...) effects console { ... }` и вызов `call p(...)` | неявный вывод ввода-вывода | Эффект объявляется в сигнатуре. |\n");
    out.push_str("| `let t: Task<T> = spawn p(args);`, `call channel_recv(ch)`, `call await(t)` | потоки/асинхронные функции без эффекта | Задачи, каналы и ожидание объявляются типизированными примитивами эффекта `async`; область процедуры структурированно дожидается дочерних задач. |\n");
    out.push_str("| `import name as alias`, обращение `alias.f(...)` | глобальные имена без импорта | Импорт только квалифицированно. |\n");
    out.push_str("| `// комментарий` | `/* ... */` | Строчные комментарии. |\n\n");
    out.push_str("Ключевые слова (`src/registry.rs`, таблица `KEYWORDS`, зарезервированы):\n\n");
    out.push_str("| Ключевое слово | Назначение |\n| --- | --- |\n");
    for keyword in registry::KEYWORDS {
        let _ = writeln!(out, "| `{}` | {} |", keyword.name, md_cell(keyword.docs));
    }
    out.push_str("\nМинимальная проверяемая точка входа:\n\n```axiom\n");
    out.push_str("entry fn inc(x: Integer) -> Integer\n");
    out.push_str("    ensure result == x + 1\n");
    out.push_str("    body x + 1\n");
    out.push_str("```\n\n");
    out
}

fn section_types() -> String {
    let mut out = String::new();
    out.push_str("## 2. Типы и домены\n\n");
    out.push_str("| Тип | Синтаксис | Описание | Ограничения среза | Срез |\n");
    out.push_str("| --- | --- | --- | --- | --- |\n");
    for ty in registry::TYPES {
        let _ = writeln!(
            out,
            "| `{}` | `{}` | {} | {} | {} |",
            ty.name,
            md_cell(ty.syntax),
            md_cell(ty.docs),
            md_cell(if ty.limits.is_empty() {
                "—"
            } else {
                ty.limits
            }),
            ty.since
        );
    }
    out.push_str("\nЦелые точные (`Integer`); диапазоны `Integer[lo..hi]` включают обе границы. `Text` — UTF-8, длина и индексы в символах Unicode. `Bytes` — бинарная строка байтов: `length`, `slice`, `concat` и `==`/`!=` работают по байтам; `HttpRequest`/`HttpResponse` хранят тело как `Bytes`, `Url` — разобранный абсолютный URL. `Option`/`Result` и `match` исчерпывающие; конструкторы `Some(x)`, `None`, `Ok(x)`, `Err(e)` — синтаксис, а не встроенные функции.\n\n");
    out
}

fn section_contracts() -> String {
    let mut out = String::from(
        "## 3. Контракты и обязательства\n\n\
- `fn`: `require` (0+), `ensure` (1+), необязательный `decreases`, затем `body expr` или блок. Все обязательства доказываются SMT; недоказанное или `unknown` блокирует сборку.\n\
- `proc`: `require` (0+), `ensure` (1+), `reads`/`modifies`/`decreases`, `effects`, затем блок операторов. Вызов процедуры — только `call p(...)`; чистая функция вызывается выражением `f(...)`.\n\
- `invariant` пишется в записи и в заголовке цикла (`while cond invariant P ...`); `decreases` — мера завершения цикла и рекурсии, неотрицательная и строго убывающая.\n\
- `result` доступен только в постусловии; `old(expr)` — состояние до вызова/итерации (в инварианте цикла запрещён).\n\
- Кванторы `forall i in lo..hi :: P` и `exists i in lo..hi :: P` ограничены целочисленным отрезком; неограниченные кванторы — спецификационные, не исполняются.\n\
- `match` обязан покрывать все варианты; последняя ветка `_` допустима. Вложенные шаблоны пока не поддерживаются.\n\
- Индексация `a[i]` требует доказанного `0 <= i < length(a)`; деление на ноль — недопустимое вычисление, его отсутствие доказывается.\n\n",
    );
    out.push_str("Контракт записи с инвариантом и перечислением задаётся рядом с типом; проверяются инварианты записей, полей и результата. Подробная семантика — `docs/language.md` §6–7.\n\n");
    out
}

fn section_effects() -> String {
    let mut out = String::from("## 4. Эффекты, entry и коды выхода\n\n");
    for effect in registry::EFFECTS {
        let ops = if effect.ops.is_empty() {
            "—".into()
        } else {
            one_list(effect.ops)
        };
        let contracts = if effect.contracts.is_empty() {
            "—".to_string()
        } else {
            effect.contracts.join("; ")
        };
        let limits = if effect.limits.is_empty() {
            "—"
        } else {
            effect.limits
        };
        let _ = writeln!(
            out,
            "- `{}` (срез {}): {} Операции: {}. Контракты: {}. Ограничения: {}",
            effect.name,
            effect.since,
            effect.docs,
            ops,
            md_cell(&contracts),
            md_cell(limits)
        );
    }
    out.push_str("\nЭффект объявляется в процедуре: `effects console, file`; вызов эффектной операции без объявленного эффекта отклоняется. Внешние операции объявляются `extern proc name(...) -> ... effects store` и выполняются хост-адаптером (`AXIOM_EFFECT_HOST`); контракт внешней операции — граница доверия.\n\n");
    out.push_str("`entry fn`/`entry proc` — ровно одна точка входа в корневом модуле. Коды выхода: `0` — успех; `1` — отказ/не найдено; `2` — неверный ввод или использование CLI; `3` — нарушено предусловие точки входа; `4` — внутренняя ошибка, отказ среды или исчерпание ресурсов. При ошибке частичный вывод не публикуется.\n\n");
    out
}

fn section_modules() -> String {
    String::from(
        "## 5. Модули, import и const\n\n\
- Один файл `name.ax` — один модуль `name`. `import name` ищет `name.ax` рядом с импортирующим файлом; `import name as alias` задаёт псевдоним. Граф импортов ациклический, все объявления верхнего уровня экспортируются.\n\
- Импортированное доступно только квалифицированно: `alias.Type`, `alias.CONST`, `alias.f(...)`, `call alias.proc(...)`, `alias.Enum::Variant(...)`, `alias.Record { ... }`. Неоднозначности и повторные псевдонимы запрещены.\n\
- `const NAME: Type = expr` (точка с запятой необязательна) — чистая тотальная неизменяемая константа; допустимы `Bool`, `Integer`/диапазоны, `Text`, записи, перечисления, `Option`, `Result`. Ссылаться можно только на ранее объявленные константы этого модуля и квалифицированные константы импортов; цикл и ссылка вперёд — ошибка.\n\
- `entry` допустим только в корневом модуле; `compile root.ax` находит и проверяет все импорты, замораживает их источники в артефакте `AXIOM_VERIFIED_V3`. `type Name = ...` — псевдоним типа; `service Name { handler: ... key: ... }` — сервисный ABI среза 6b.1 (без `entry` в том же модуле).\n\
- Навигация без Z3: `axiom map examples/modules/main.ax --outline`, `--deps`, `axiom show --callers l.add --file examples/modules/main.ax`.\n\n",
    )
}

fn builtin_group(b: &Builtin) -> &'static str {
    if let Some(effect) = b.effect {
        return match effect {
            "console" => "Консоль",
            "file" => "Файлы",
            "clock" => "Часы",
            "random" => "Случайность",
            "scheduler" => "Планировщик",
            "async" => "Асинхронность",
            _ => "Прочее",
        };
    }
    match b.kind {
        BuiltinKind::Special => "Специальные формы",
        BuiltinKind::Proc => "Прочее",
        BuiltinKind::Function => match b.name {
            "list_empty"
            | "list_singleton"
            | "list_prepend"
            | "list_append"
            | "list_head"
            | "list_tail"
            | "list_reverse"
            | "list_slice"
            | "list_contains"
            | "list_index_of"
            | "list_insert"
            | "list_remove"
            | "list_sort"
            | "array_to_list"
            | "list_to_array" => "Списки",
            "map_empty"
            | "map_put"
            | "map_get"
            | "map_contains"
            | "map_size"
            | "map_remove"
            | "map_keys"
            | "map_values"
            | "map_merge" => "Отображения",
            "set_empty" | "set_insert" | "set_remove" | "set_contains" | "set_size" => "Множества",
            "json_parse" | "json_encode" => "JSON",
            "int_to_text" | "parse_int" | "parse_bool" => "Разбор и преобразование",
            "text_to_bytes" | "bytes_to_text" | "bytes_to_hex" | "bytes_from_hex"
            | "bytes_to_base64" | "bytes_from_base64" | "percent_encode" | "percent_decode" => {
                "Bytes и кодеки"
            }
            "url_parse" | "url_format" | "url_parse_query" | "url_format_query" => "URL и query",
            "http_parse_request"
            | "http_format_request"
            | "http_parse_response"
            | "http_format_response"
            | "http_header_get"
            | "http_header_put"
            | "http_header_remove" => "HTTP wire-кодек и заголовки",
            _ => "Текст и срезы",
        },
    }
}

fn builtin_heading(b: &Builtin) -> &'static str {
    match (b.kind, b.effect) {
        (BuiltinKind::Function, _) => "fn",
        (BuiltinKind::Special, _) => "специальная форма",
        (BuiltinKind::Proc, Some(effect)) => match effect {
            "console" => "proc (console)",
            "file" => "proc (file)",
            "clock" => "proc (clock)",
            "random" => "proc (random)",
            "scheduler" => "proc (scheduler)",
            "async" => "proc (async)",
            _ => "proc",
        },
        (BuiltinKind::Proc, None) => "proc",
    }
}

fn section_builtins() -> String {
    let mut out = String::from(
        "## 6. Встроенные функции — точные сигнатуры\n\n\
Сигнатуры сгенерированы из таблицы `registry::BUILTINS` (та же таблица, что использует типизатор). Формат: вид, сигнатура, эффект, контракты, описание, ограничения, срез. `Option`/`Result`-конструкторы и `match` — синтаксис языка, не функции.\n\n",
    );
    let mut current_group = "";
    for b in registry::BUILTINS {
        let group = builtin_group(b);
        if group != current_group {
            current_group = group;
            let _ = writeln!(out, "### {group}");
        }
        let effect = b
            .effect
            .map(|e| format!(" [effects {e}]"))
            .unwrap_or_default();
        let _ = write!(
            out,
            "- {} `{}`{} — {}. Срез: {}.",
            builtin_heading(b),
            b.signature,
            effect,
            b.docs.trim_end_matches('.'),
            b.since
        );
        if !b.contracts.is_empty() {
            let _ = write!(out, " Контракты: {}.", one_list(b.contracts));
        }
        if !b.limits.is_empty() {
            let _ = write!(out, " Ограничения: {}.", b.limits.trim_end_matches('.'));
        }
        out.push('\n');
    }
    out.push('\n');
    out
}

fn section_limits() -> String {
    String::from(
        "## 7. Подводные камни и границы доверия\n\n\
- `json_parse`/`json_encode`, операции `Text`/`List`/`Map` и часть арифметики коллекций аксиоматизированы в SMT, а не доказаны из нативной реализации; конкретное поведение обеспечивает рантайм и тесты. Расширенные операции `List`/`Map` и структурное равенство элементов/ключей в рантайме используют дескрипторы типов; SMT-модель задаёт их аксиомами (длины, индексы, вхождения, порядок `list_sort`, ключи/значения `Map`), поэтому `list_sort`, порядок обхода `Map` и сравнение составных ключей — граница доверия рантайма. `Set<T>` в SMT — экстенсиональный массив `(Array T Bool)`: `set_contains`/`set_insert`/`set_remove` — это `select`/`store`, равенство множеств работает без учёта порядка вставки; неинтерпретирована только `set_size` (аксиомы для пустого/вставки/удаления), а конкретный порядок элементов в рантайме — граница доверия.\n\
- `==`/`!=` и `<`/`<=`/`>`/`>=` поддерживают скаляры и структурные типы (записи, перечисления, `Option`, `Result`, `List`, `Map`, `Set`, `Json`, HTTP-записи, `Bytes`): записи и коллекции сравниваются лексикографически, `None < Some`, `Ok < Err`, варианты перечислений по порядку объявления, `Map` — по каноническим отсортированным парам, `Set` — по отсортированным элементам; равенство `Set` экстенсионально (множества равны, если совпадают элементы, независимо от порядка вставки), пустое множество наименьшее; `Array`/`Slice` не сравниваются; вложенные шаблоны `match` не поддерживаются.\n\
- Ключи `Map` — `Bool`/`Integer`/`Text` или структурный тип без `Array`/`Slice` (записи, перечисления, `Option`/`Result`/`List`/`Map`), а элементы `list_contains`/`list_index_of` — тот же класс типов; `Array`/`Slice` ключами и элементами этих операций не служат. `list_slice` несёт обязательство `0 <= lo <= hi <= length(xs)`; `list_insert`/`list_remove` возвращают `None` вне диапазона, `list_sort` работает только для `List<Integer>`/`List<Text>`, порядок `map_keys`/`map_values` — порядок первого добавления ключа. `Set<T>` поддерживает `set_empty`, `set_insert`, `set_remove`, `set_contains`, `set_size`; элементы `Set` — только `Bool`, `Integer` или `Text`.\n\
- `Text` и срезы: `length` и индексы считаются в символах Unicode; срез массива `slice` — неизменяемый снимок. Равенство `Array`/`Slice` не поддерживается.\n\
- `parse_int`, `parse_bool`, `json_parse` и файловые/консольные операции — доверенная часть рантайма; ошибка ввода-вывода завершает программу кодом 4, ошибка разбора возвращает `Result::Err`.\n\
- `Bytes`, `HttpRequest`/`HttpResponse` (тело `Bytes`) и `Url` — значения рантайма; `text_to_bytes`/`bytes_to_text`, `percent_encode`/`percent_decode`, `url_*` и `http_*` в SMT аксиоматизированы частично (непустота `Err`, инварианты разобранных HTTP-записей, `bytes_from_hex`/`bytes_from_base64`-roundtrip, длина hex/slice/concat). Обратность `text_to_bytes`/`bytes_to_text` и `percent_encode`/`percent_decode` гарантируется рантаймом и тестами, а не SMT-аксиомами. Лимиты HTTP: 65536 байт wire, 100 заголовков, имя 256, значение 8192, 1024 chunk-а; URL/query — 4096 байт, 256 параметров.\n\
- `Bytes` в JSON-границе сервисов (`extern proc`/эффекты) кодируется base64-строкой; `HttpRequest.body`/`HttpResponse.body` — `Bytes`.\n\
- Монотонность `now_ms()` проверяется рантайм-тестами, а не отдельным SMT-доказательством; `random_bounded` воспроизводим через `AXIOM_RANDOM_SEED`.\n\
- `network_request`/`network_retry` — HTTP/1.1 без TLS: частичный отказ приходит типизированным `Err(NetworkError)` (`Timeout`/`Unavailable`/`Protocol`/`LimitExceeded`); `network_retry` повторяет только `Timeout`/`Unavailable` до `max_attempts` раз и требует непустой `idempotency_key`; успешный ответ кэшируется по ключу (повтор возвращает тот же `Ok` без новой попытки); лимиты — `timeout_ms`, `AXIOM_NETWORK_MAX_RESPONSE_BYTES`, `AXIOM_NETWORK_MAX_HEADERS`, `AXIOM_NETWORK_MAX_REQUESTS`. В SMT идемпотентность моделируется ghost-кэшем Ok-ответов по ключу; конкретный транспорт и лимиты — доверенная часть рантайма и провайдера `std.test.Network`.\n\
- Сертификаты Z3 пока не проверяются; ответы решателя входят в доверенную базу. `--no-synth` — совместимый синоним явного режима; автоматического синтеза тел нет.\n\
- Не используйте недоказанные допущения: отказ SMT, тайм-аут и `unknown` блокируют сборку и не считаются доказательством. `compile --release` (срез E/S1) снимает только заранее доказанные проверки границ массивов; по умолчанию проверки остаются.\n\
- Задачи среза 6c: `spawn p(args)` создаёт задачу-процедуру (до 8 аргументов, без массивов/срезов); процедура-цель не может объявлять `reads`/`modifies`, поэтому задачи не разделяют изменяемое состояние и общаются только через типизированные каналы `Channel<T>`. `await(task)`, `await_timeout(task, ms)`, `channel_recv(ch)` и `select_recv(channels, ms)` — кооперативные точки приостановки; отмена (`cancel`) кооперативная и проверяется в этих точках, а также после вызовов процедур и `sleep_ms`. Выход из процедуры (`scope_exit`) структурированно дожидается дочерних задач, а при отмене — отменяет и дожидается их. `Task<T>`/`Channel<T>` — непрозрачные дескрипторы: в SMT они имеют сорт `Int`, не сравниваются через `==` и не сериализуются в JSON; handle задачи действителен только внутри создавшей его области. Сетевой эффект `network`, владение M3 (`view T`/`move`/`to_owned`) и `axiom fmt` уже реализованы; `axiom lint`/`rewrite` и пользовательские провайдеры эффектов на `.ax` (P5) остаются в плане; в справочнике описано только то, что реально есть в компиляторе.\n\n",
    )
}

fn normalized_example(source: &str) -> String {
    source
        .replace("\r\n", "\n")
        .replace('\r', "\n")
        .trim_end()
        .to_string()
}

fn section_examples() -> String {
    let mut out = String::from("## 8. Примеры\n\n");
    out.push_str("### Чистая точка входа (`examples/max.ax`)\n\n```axiom\n");
    out.push_str(&normalized_example(include_str!("../examples/max.ax")));
    out.push_str("\n```\n\n");
    out.push_str(
        "### Запись с инвариантом, перечисление и `match` (`examples/accounts.ax`)\n\n```axiom\n",
    );
    out.push_str(&normalized_example(include_str!("../examples/accounts.ax")));
    out.push_str("\n```\n\n");
    out.push_str("### Процедура с эффектом `console` и `match`\n\n```axiom\n");
    out.push_str("proc announce(value: Option<Integer>)\n");
    out.push_str("    effects console\n");
    out.push_str("    ensure true\n");
    out.push_str("{\n");
    out.push_str("    let text: Text = match value {\n");
    out.push_str("        Some(n) => int_to_text(n),\n");
    out.push_str("        None => \"none\"\n");
    out.push_str("    };\n");
    out.push_str("    call println(text);\n");
    out.push_str("}\n");
    out.push_str("```\n\n");
    out.push_str("Больше примеров: `examples/stream_commands.ax`, `examples/protocol_data.ax`, `examples/bank_events.ax`, `examples/network_client.ax`, `examples/stage6c_concurrency.ax`, `examples/modules/main.ax`.\n\n");
    out
}

fn section_search_checklist() -> String {
    String::from(
        "## 9. Сначала поиск существующего\n\n\
Перед написанием любого helper'а (даже маленького) проверьте, нет ли готового:\n\n\
1. `axiom search <kw>` — офлайн-поиск по встроенным/std и модулям проекта (подстрока без учёта регистра; `--kind`, `--format=json`).\n\
2. `axiom guide builtins` или `axiom map --sig 'Text.*'` — точные сигнатуры встроенных функций (офлайн, без Z3).\n\
3. `axiom show --docs SYM` — описание, ограничения и срез символа; `axiom map PATH --outline` — объявления проекта.\n\n\
В стандартной библиотеке уже есть `Text`/`Bytes`/`List`/`Map`/`Set`/`Option`/`Result`/JSON/URL/HTTP-кодеки/файлы/консоль/часы/случайность/планировщик; переписывать их в проекте не нужно.\n",
    )
}

pub(super) fn emit_markdown() -> String {
    let mut out = String::new();
    out.push_str("<!-- schema: axiom.agent-reference.v1 -->\n");
    out.push_str("<!-- СГЕНЕРИРОВАНО компилятором AxiomForge; НЕ РЕДАКТИРОВАТЬ ВРУЧНУЮ. -->\n");
    out.push_str(
        "<!-- Перегенерация: cargo run -- guide --emit-markdown > docs/agent-reference.md -->\n",
    );
    out.push_str(
        "<!-- Проверка дрейфа: cargo run -- guide --check docs/agent-reference.md -->\n\n",
    );
    out.push_str("# AxiomForge — справочник для агента\n\n");
    let _ = writeln!(
        out,
        "> Схема: `{SCHEMA}`. Документ генерируется из таблиц компилятора (`src/registry.rs`, `src/outcome.rs`) \
         и проверяется на дрейф в CI. Ручные заметки «пиши / не пиши» и подводные камни \
         лежат в шаблоне `src/guide.rs` и проверяются тестами. План среза — `docs/agent-reference-plan.md`.\n"
    );
    out.push_str(&section_syntax());
    out.push_str(&section_types());
    out.push_str(&section_contracts());
    out.push_str(&section_effects());
    out.push_str(&section_modules());
    out.push_str(&section_builtins());
    out.push_str(&section_limits());
    out.push_str(&section_examples());
    out.push_str(&section_search_checklist());
    out
}

fn topic_section(topic: &str) -> Option<String> {
    Some(match topic {
        "syntax" => section_syntax(),
        "types" => section_types(),
        "contracts" => section_contracts(),
        "effects" => section_effects(),
        "modules" => section_modules(),
        "builtins" => section_builtins(),
        "limits" => section_limits(),
        _ => return None,
    })
}

fn overview_text() -> String {
    let mut out = String::new();
    out.push_str("AxiomForge — справочник для агента (запуск без Z3).\n\nТемы:\n");
    for (name, title) in TOPICS {
        let _ = writeln!(out, "  {name:<10} — {title}");
    }
    out.push_str("\nКоманды: `axiom guide <topic>`, `axiom guide --emit-markdown`, `axiom guide --check PATH`, `axiom map --sig PATTERN`, `axiom show --docs SYM`, `axiom search <kw>`.\n");
    out
}

fn topics_json() -> String {
    TOPICS
        .iter()
        .map(|(name, _)| json_string(name))
        .collect::<Vec<_>>()
        .join(",")
}

fn write_json(topic: Option<&str>, text: &str) {
    let topic_json = topic.map(json_string).unwrap_or_else(|| "null".to_string());
    let document = format!(
        "{{\"schema\":\"axiom.guide.v1\",\"command\":\"guide\",\"topic\":{},\"topics\":[{}],\"text\":{}}}",
        topic_json,
        topics_json(),
        json_string(text)
    );
    super::write_stdout_json(&document);
}

fn print_text(text: &str) {
    let mut out = std::io::stdout();
    let _ = out.write_all(text.as_bytes());
    let _ = out.flush();
}

fn run(args: &[String]) -> Result<(), ToolError> {
    let mut json = false;
    let mut emit_markdown_flag = false;
    let mut check: Option<String> = None;
    let mut positional: Vec<String> = Vec::new();
    let mut iter = args.iter().cloned().peekable();
    while let Some(arg) = iter.next() {
        match arg.as_str() {
            "--format=json" => json = true,
            "--format=text" => json = false,
            "--format" => match iter.next().as_deref() {
                Some("json") => json = true,
                Some("text") => json = false,
                _ => return Err(ToolError::usage("unknown format; expected text or json")),
            },
            "--emit-markdown" => emit_markdown_flag = true,
            "--check" => {
                check = Some(
                    iter.next()
                        .ok_or_else(|| ToolError::usage("missing PATH for --check"))?,
                );
            }
            other if other.starts_with('-') => {
                return Err(ToolError::usage(format!("unknown option {other}")));
            }
            other => positional.push(other.to_string()),
        }
    }
    if emit_markdown_flag && check.is_some() {
        return Err(ToolError::usage(
            "--emit-markdown and --check are mutually exclusive",
        ));
    }
    if emit_markdown_flag {
        if !positional.is_empty() {
            return Err(ToolError::usage(
                "--emit-markdown does not take a topic or symbol",
            ));
        }
        let markdown = emit_markdown();
        let mut out = std::io::stdout();
        out.write_all(markdown.as_bytes())
            .map_err(|e| ToolError::input(format!("cannot write stdout: {e}")))?;
        out.flush()
            .map_err(|e| ToolError::input(format!("cannot write stdout: {e}")))?;
        return Ok(());
    }
    if let Some(path) = check {
        if !positional.is_empty() {
            return Err(ToolError::usage("--check does not take a topic"));
        }
        let markdown = emit_markdown();
        let actual = std::fs::read(&path)
            .map_err(|e| ToolError::input(format!("cannot read {path}: {e}")))?;
        if actual == markdown.as_bytes() {
            return Ok(());
        }
        let _ = json;
        return Err(ToolError {
            code: 1,
            diagnostic: Diagnostic::new(
                Kind::InvalidInput,
                format!(
                    "agent reference {path} is out of date; regenerate with: cargo run -- guide --emit-markdown > {path}"
                ),
            ),
        });
    }
    if positional.len() > 1 {
        return Err(ToolError::usage(
            "guide expects at most one topic (syntax|types|contracts|effects|modules|builtins|limits|list)",
        ));
    }
    let topic = positional.first().map(String::as_str);
    match topic {
        Some("list") => {
            let names = TOPICS
                .iter()
                .map(|(name, _)| *name)
                .collect::<Vec<_>>()
                .join("\n");
            if json {
                write_json(None, &names);
            } else {
                print_text(&format!("{names}\n"));
            }
            Ok(())
        }
        None => {
            let text = overview_text();
            if json {
                write_json(None, &text);
            } else {
                print_text(&text);
            }
            Ok(())
        }
        Some(name) => {
            let Some(text) = topic_section(name) else {
                return Err(ToolError::not_found(format!("unknown guide topic: {name}")));
            };
            if json {
                write_json(Some(name), &text);
            } else {
                print_text(&text);
            }
            Ok(())
        }
    }
}
