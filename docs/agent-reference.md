<!-- schema: axiom.agent-reference.v1 -->
<!-- СГЕНЕРИРОВАНО компилятором AxiomForge; НЕ РЕДАКТИРОВАТЬ ВРУЧНУЮ. -->
<!-- Перегенерация: cargo run -- guide --emit-markdown > docs/agent-reference.md -->
<!-- Проверка дрейфа: cargo run -- guide --check docs/agent-reference.md -->

# AxiomForge — справочник для агента

> Схема: `axiom.agent-reference.v1`. Документ генерируется из таблиц компилятора (`src/registry.rs`, `src/outcome.rs`) и проверяется на дрейф в CI. Ручные заметки «пиши / не пиши» и подводные камни лежат в шаблоне `src/guide.rs` и проверяются тестами. План среза — `docs/agent-reference-plan.md`.

## 1. Синтаксис: пиши / не пиши

| Пиши (AxiomForge) | Не пиши (привычный синтаксис) | Зачем |
| --- | --- | --- |
| `entry fn f(x: Integer) -> Integer` + `ensure ...` + `body expr` | `fn main() { return ...; }` | Точка входа объявляется `entry`; чистая функция состоит из выражения `body`. |
| `fn` — чистая функция; `proc` — процедура с блоком и эффектами | `def` / `function` со скрытыми эффектами | Вердикт и эффекты проверяются явно. |
| `require ...`, `ensure ...`, `invariant ...` | `// @param`, `assert` вместо контракта | Контракт доказывается SMT, а не комментируется. |
| `let x: T = expr;` — неизменяемая; `var x: T := expr;` — изменяемая | `let mut x`, вывод типа без типа | Тип объявляется явно; изменяемость различается `let`/`var`. |
| `x := expr;` — присваивание; `==` — сравнение | `=` для сравнения или присваивания | `:=` меняет только `var`. |
| `if c then a else b` — выражение | тернарный `c ? a : b` | `if` возвращает значение. |
| `match x { Some(v) => ..., None => ... }` | неполный `switch`, `?:` на `Option` | `match` исчерпывающий. |
| `Integer`, `Integer[lo..hi]`, `Bool`, `Text`, `Array<T>`, `List<T>`, `Map<K,V>` | `i32`, `u64`, `String`, `Vec<T>` | Целые точные; домены с включёнными границами. |
| `proc p(...) effects console { ... }` и вызов `call p(...)` | неявный вывод ввода-вывода | Эффект объявляется в сигнатуре. |
| `let t: Task<T> = spawn p(args);`, `call channel_recv(ch)`, `call await(t)` | потоки/асинхронные функции без эффекта | Задачи, каналы и ожидание объявляются типизированными примитивами эффекта `async`; область процедуры структурированно дожидается дочерних задач. |
| `import name as alias`, обращение `alias.f(...)` | глобальные имена без импорта | Импорт только квалифицированно. |
| `// комментарий` | `/* ... */` | Строчные комментарии. |

Ключевые слова (`src/registry.rs`, таблица `KEYWORDS`, зарезервированы):

| Ключевое слово | Назначение |
| --- | --- |
| `fn` | Чистая функция. |
| `proc` | Процедура с блоком операторов. |
| `type` | Псевдоним доменного типа. |
| `entry` | Точка входа программы. |
| `extern` | Объявление внешней процедуры. |
| `Array` | Изменяемый массив фиксированной длины. |
| `Integer` | Точное целое. |
| `Bool` | Логическое значение. |
| `Text` | Текст UTF-8. |
| `String` | Синоним Text. |
| `Slice` | Снимок элементов массива. |
| `Option` | Some(x) или None. |
| `Result` | Ok(x) или Err(e). |
| `true` | Истина. |
| `false` | Ложь. |
| `if` | Ветвление-выражение. |
| `then` | Ветвь if. |
| `else` | Альтернативная ветвь if. |
| `not` | Отрицание. |
| `and` | Конъюнкция с коротким замыканием. |
| `or` | Дизъюнкция с коротким замыканием. |
| `in` | Проверка принадлежности конечному множеству. |
| `result` | Результат вызова в постусловии. |
| `require` | Предусловие. |
| `requires` | Синоним require. |
| `ensure` | Постусловие. |
| `ensures` | Синоним ensure. |
| `var` | Изменяемая локальная переменная. |
| `let` | Неизменяемая локальная привязка. |
| `while` | Цикл с инвариантами. |
| `invariant` | Инвариант записи или цикла. |
| `decreases` | Мера завершения. |
| `assert` | Утверждение процедуры. |
| `return` | Возврат из процедуры. |
| `reads` | Множество чтения процедуры. |
| `modifies` | Множество изменения процедуры. |
| `effects` | Список эффектов процедуры. |
| `forall` | Квантор всеобщности. |
| `exists` | Квантор существования. |
| `old` | Значение до вызова или итерации. |
| `length` | Встроенная длина. |
| `call` | Вызов процедуры. |
| `break` | Выход из цикла. |
| `continue` | Переход к следующей итерации. |
| `record` | Запись. |
| `enum` | Перечисление. |
| `match` | Сопоставление с образцом. |
| `import` | Импорт модуля. |
| `as` | Псевдоним импорта. |
| `const` | Именованная константа. |
| `test` | Декларация теста с эффектами и блоком утверждений. |
| `provide` | Привязка провайдеров эффектов внутри теста. |
| `spawn` | Запуск задачи-процедуры в структурированной области. |

Минимальная проверяемая точка входа:

```axiom
entry fn inc(x: Integer) -> Integer
    ensure result == x + 1
    body x + 1
```

## 2. Типы и домены

| Тип | Синтаксис | Описание | Ограничения среза | Срез |
| --- | --- | --- | --- | --- |
| `Integer` | `Integer \| Integer[lo..hi]` | Точное целое произвольной разрядности; диапазон с включёнными границами. | Арифметика точная; деление на ноль — недопустимое вычисление. | 0.2 |
| `Bool` | `Bool` | Логическое значение true/false. | — | 0.2 |
| `Text` | `Text` | Текст UTF-8; длина и индексы в символах Unicode. | Равенство поддерживается для Text. | 6a |
| `String` | `String = Text` | Синоним Text. | — | 6a |
| `Array` | `Array<T>` | Изменяемый массив фиксированной длины; индексация требует доказанных границ. | Элементом не может быть Slice. | 4 |
| `Slice` | `Slice<T>` | Срез массива; в текущем рантайме неизменяемый снимок элементов. | Элементом не может быть Slice. | 4 |
| `Option` | `Option<T>` | Вариант Some(x) или None. | — | 6a |
| `Result` | `Result<T, E>` | Вариант Ok(x) или Err(e). | — | 6a |
| `List` | `List<T>` | Неизменяемая последовательность; доступ по индексу с доказанной границей. | Равенство и сравнение List пока не поддерживаются. | 6a.2 |
| `Map` | `Map<K, V>` | Неизменяемое отображение ключей в значения. | Ключ только Bool, Integer или Text; равенство Map пока не поддерживается. | 6a.2 |
| `Json` | `Json ::= Null \| Bool(Bool) \| Int(Integer) \| Text(Text) \| Array(List<Json>) \| Object(Map<Text, Json>)` | Встроенное перечисление JSON-значений. | JSON-числа в текущем срезе только целые. | 6a.2 |
| `HttpRequest` | `HttpRequest { method: Text, path: Text, query: Text, headers: Map<Text, Text>, body: Text }` | Встроенная запись HTTP-запроса с инвариантом непустых method и path. | — | 6a.2 |
| `HttpResponse` | `HttpResponse { status: Integer, headers: Map<Text, Text>, body: Text }` | Встроенная запись HTTP-ответа с инвариантом 100 <= status <= 599. | — | 6a.2 |
| `Task` | `Task<T>` | Дескриптор задачи, возвращающей T; создаётся оператором spawn. | Дескриптор действителен внутри создавшей его области; нельзя сравнивать через == и возвращать из области. | 6c |
| `Channel` | `Channel<T>` | Дескриптор типизированного FIFO-канала значений T. | Значения копируются в хранилище канала и из него; нельзя сравнивать через ==. | 6c |

Целые точные (`Integer`); диапазоны `Integer[lo..hi]` включают обе границы. `Text` — UTF-8, длина и индексы в символах Unicode. `Option`/`Result` и `match` исчерпывающие; конструкторы `Some(x)`, `None`, `Ok(x)`, `Err(e)` — синтаксис, а не встроенные функции.

## 3. Контракты и обязательства

- `fn`: `require` (0+), `ensure` (1+), необязательный `decreases`, затем `body expr` или блок. Все обязательства доказываются SMT; недоказанное или `unknown` блокирует сборку.
- `proc`: `require` (0+), `ensure` (1+), `reads`/`modifies`/`decreases`, `effects`, затем блок операторов. Вызов процедуры — только `call p(...)`; чистая функция вызывается выражением `f(...)`.
- `invariant` пишется в записи и в заголовке цикла (`while cond invariant P ...`); `decreases` — мера завершения цикла и рекурсии, неотрицательная и строго убывающая.
- `result` доступен только в постусловии; `old(expr)` — состояние до вызова/итерации (в инварианте цикла запрещён).
- Кванторы `forall i in lo..hi :: P` и `exists i in lo..hi :: P` ограничены целочисленным отрезком; неограниченные кванторы — спецификационные, не исполняются.
- `match` обязан покрывать все варианты; последняя ветка `_` допустима. Вложенные шаблоны пока не поддерживаются.
- Индексация `a[i]` требует доказанного `0 <= i < length(a)`; деление на ноль — недопустимое вычисление, его отсутствие доказывается.

Контракт записи с инвариантом и перечислением задаётся рядом с типом; проверяются инварианты записей, полей и результата. Подробная семантика — `docs/language.md` §6–7.

## 4. Эффекты, entry и коды выхода

- `console` (срез 6a): Стандартный ввод и вывод. Операции: `read_line`, `print`, `println`, `println_int`, `println_bool`. Контракты: read_line() -> Option<Text>: None означает конец ввода. Ограничения: Ошибка ввода-вывода завершает программу кодом 4.
- `file` (срез 6a): Чтение и запись файлов UTF-8. Операции: `read_file`, `write_file`. Контракты: read_file(path) -> Text; write_file(path, text). Ограничения: Ошибка файловой системы завершает программу кодом 4.
- `clock` (срез 6a): Монотонные часы и ожидание. Операции: `now_ms`, `sleep_ms`. Контракты: now_ms() >= 0; sleep_ms(ms): ms >= 0. Ограничения: Монотонность последовательных вызовов проверяется рантайм-тестами.
- `random` (срез 6a): Ограниченное детерминированное псевдослучайное целое. Операции: `random_bounded`. Контракты: random_bounded(bound): bound > 0; 0 <= random_bounded(bound) < bound. Ограничения: Seed задаётся AXIOM_RANDOM_SEED.
- `scheduler` (срез 6a): Детерминированный планировщик одноразовых таймеров с явным временем. Операции: `scheduler_new`, `scheduler_schedule`, `scheduler_cancel`, `scheduler_next_due`, `scheduler_take`. Контракты: scheduler_new() > 0; scheduler_schedule(handle, event_id, due_ms, payload): handle > 0, event_id > 0, due_ms >= 0; scheduler_cancel/take(handle, event_id): handle > 0, event_id > 0; scheduler_next_due(handle, now_ms): handle > 0, now_ms >= 0. Ограничения: Порядок событий — по (due_ms, event_id).
- `async` (срез 6c): Кооперативные задачи, типизированные каналы, ожидание и отмена. Операции: `channel_new`, `channel_send`, `channel_recv`, `channel_try_recv`, `channel_close`, `channel_is_closed`, `select_recv`, `await`, `await_timeout`, `cancel`, `task_cancelled`. Контракты: select_recv/await_timeout: timeout_ms >= -1; channel_recv/await возвращают None при закрытии канала или отмене задачи. Ограничения: Детерминированный однопоточный планировщик: в каждый момент выполняется одна задача; переключение — в точках приостановки. Отмена кооперативная.
- `network` (срез 6c): Сетевой эффект планируется в срезе 6c. Операции: —. Контракты: —. Ограничения: Встроенных операций в текущем срезе нет.
- `store` (срез 6a): Внешние операции хранилища через extern proc. Операции: —. Контракты: —. Ограничения: Интерфейс задаётся объявлением extern proc в программе; транспорт — AXIOM_EFFECT_HOST.
- `events` (срез 6a): Внешние операции событий через extern proc. Операции: —. Контракты: —. Ограничения: Интерфейс задаётся объявлением extern proc в программе; транспорт — AXIOM_EFFECT_HOST.
- `http` (срез 6a): Внешние HTTP-операции через extern proc. Операции: —. Контракты: —. Ограничения: Интерфейс задаётся объявлением extern proc в программе; транспорт — AXIOM_EFFECT_HOST.

Эффект объявляется в процедуре: `effects console, file`; вызов эффектной операции без объявленного эффекта отклоняется. Внешние операции объявляются `extern proc name(...) -> ... effects store` и выполняются хост-адаптером (`AXIOM_EFFECT_HOST`); контракт внешней операции — граница доверия.

`entry fn`/`entry proc` — ровно одна точка входа в корневом модуле. Коды выхода: `0` — успех; `1` — отказ/не найдено; `2` — неверный ввод или использование CLI; `3` — нарушено предусловие точки входа; `4` — внутренняя ошибка, отказ среды или исчерпание ресурсов. При ошибке частичный вывод не публикуется.

## 5. Модули, import и const

- Один файл `name.ax` — один модуль `name`. `import name` ищет `name.ax` рядом с импортирующим файлом; `import name as alias` задаёт псевдоним. Граф импортов ациклический, все объявления верхнего уровня экспортируются.
- Импортированное доступно только квалифицированно: `alias.Type`, `alias.CONST`, `alias.f(...)`, `call alias.proc(...)`, `alias.Enum::Variant(...)`, `alias.Record { ... }`. Неоднозначности и повторные псевдонимы запрещены.
- `const NAME: Type = expr` (точка с запятой необязательна) — чистая тотальная неизменяемая константа; допустимы `Bool`, `Integer`/диапазоны, `Text`, записи, перечисления, `Option`, `Result`. Ссылаться можно только на ранее объявленные константы этого модуля и квалифицированные константы импортов; цикл и ссылка вперёд — ошибка.
- `entry` допустим только в корневом модуле; `compile root.ax` находит и проверяет все импорты, замораживает их источники в артефакте `AXIOM_VERIFIED_V3`. `type Name = ...` — псевдоним типа; `service Name { handler: ... key: ... }` — сервисный ABI среза 6b.1 (без `entry` в том же модуле).
- Навигация без Z3: `axiom map examples/modules/main.ax --outline`, `--deps`, `axiom show --callers l.add --file examples/modules/main.ax`.

## 6. Встроенные функции — точные сигнатуры

Сигнатуры сгенерированы из таблицы `registry::BUILTINS` (та же таблица, что использует типизатор). Формат: вид, сигнатура, эффект, контракты, описание, ограничения, срез. `Option`/`Result`-конструкторы и `match` — синтаксис языка, не функции.

### Текст и срезы
- fn `length(value: Text | Array<T> | Slice<T> | List<T>) -> Integer` — Длина текста в символах Unicode, массива, среза или списка. Срез: 6a. Контракты: `0 <= result`. Ограничения: Для Text длина считается в символах Unicode, а не в байтах UTF-8.
- fn `slice(value: Text | Array<T> | Slice<T>, lo: Integer, hi: Integer) -> Text | Slice<T>` — Срез текста либо снимок элементов массива в полуинтервале [lo, hi). Срез: 6a. Контракты: `0 <= lo <= hi <= length(value)`. Ограничения: Срез массива в текущем рантайме является неизменяемым снимком.
- fn `starts_with(text: Text, prefix: Text) -> Bool` — Проверяет, начинается ли текст с данного префикса. Срез: 6a.
- fn `ends_with(text: Text, suffix: Text) -> Bool` — Проверяет, заканчивается ли текст данным суффиксом. Срез: 6a.2.
- fn `text_index_of(text: Text, pattern: Text) -> Integer` — Индекс первого вхождения подстроки в символах Unicode или -1; пустая подстрока находится в позиции 0. Срез: 6a.2. Контракты: `result >= -1`, `result <= length(text)`.
- fn `split(text: Text, separator: Text) -> List<Text>` — Разбивает текст по разделителю; для пустого разделителя возвращает одноэлементный список. Срез: 6a.2. Контракты: `length(result) >= 1`. Ограничения: В SMT-модели функция аксиоматизирована, конкретное поведение даёт рантайм.
- fn `join(parts: List<Text>, separator: Text) -> Text` — Склеивает список текстов через разделитель. Срез: 6a.2. Контракты: `join(split(text, separator), separator) == text`. Ограничения: В SMT-модели функция аксиоматизирована, конкретное поведение даёт рантайм.
- fn `concat(left: Text, right: Text) -> Text` — Конкатенация двух текстов (то же, что оператор + для Text). Срез: 6a.
- fn `trim(text: Text) -> Text` — Удаляет пробельные символы по краям текста. Срез: 6a.
### Разбор и преобразование
- fn `int_to_text(value: Integer) -> Text` — Десятичное представление точного целого. Срез: 6a.
- fn `parse_int(text: Text) -> Result<Integer, Text>` — Разбирает точное целое произвольной длины или возвращает текст ошибки. Срез: 6a. Ограничения: Разбор — доверенная часть рантайма и аксиоматизирован в SMT.
- fn `parse_bool(text: Text) -> Result<Bool, Text>` — Разбирает true/false или возвращает текст ошибки. Срез: 6a.
### Списки
- fn `list_empty() -> List<T>` — Пустой неизменяемый список; требует контекста типа List<T>. Срез: 6a.2.
- fn `list_singleton(x: T) -> List<T>` — Одноэлементный список; требует контекста типа List<T>. Срез: 6a.2.
- fn `list_prepend(x: T, xs: List<T>) -> List<T>` — Добавляет элемент в начало списка. Срез: 6a.2.
- fn `list_append(xs: List<T>, ys: List<T>) -> List<T>` — Конкатенация двух списков. Срез: 6a.2. Ограничения: Равенство и сравнение List в языке пока не поддерживаются.
### Отображения
- fn `map_empty() -> Map<K, V>` — Пустое неизменяемое отображение; требует контекста типа Map<K, V>. Срез: 6a.2. Ограничения: Ключи Map: Bool, Integer или Text.
- fn `map_put(m: Map<K, V>, k: K, v: V) -> Map<K, V>` — Возвращает отображение с заменённым или добавленным ключом. Срез: 6a.2. Ограничения: Ключи Map: Bool, Integer или Text.
- fn `map_get(m: Map<K, V>, k: K) -> Option<V>` — Значение по ключу или None. Срез: 6a.2.
- fn `map_contains(m: Map<K, V>, k: K) -> Bool` — Проверяет наличие ключа в отображении. Срез: 6a.2.
- fn `map_size(m: Map<K, V>) -> Integer` — Число пар в отображении. Срез: 6a.2. Контракты: `0 <= result`.
### JSON
- fn `json_parse(text: Text) -> Result<Json, Text>` — Разбирает JSON в значение Json или возвращает текст ошибки. Срез: 6a.2. Ограничения: JSON-числа только целые; в SMT функция аксиоматизирована, нативный парсер — доверенная часть рантайма.
- fn `json_encode(value: Json) -> Text` — Сериализует значение Json в компактный JSON. Срез: 6a.2. Контракты: `json_parse(json_encode(value)) == Ok(value)`. Ограничения: В SMT функция аксиоматизирована, нативный энкодер — доверенная часть рантайма.
### Специальные формы
- специальная форма `old(expr: T) -> T` — Значение выражения до вызова или в начале итерации; допустим только в ensure и постусловиях. Срез: 6a. Ограничения: Запрещён в инвариантах цикла и в обычных выражениях; в SMT подставляется состояние до вызова.
### Консоль
- proc (console) `read_line() -> Option<Text>` [effects console] — Читает очередную строку стандартного ввода; конец ввода — None. Срез: 6a. Ограничения: Ошибка ввода-вывода завершает программу кодом 4.
- proc (console) `print(text: Text)` [effects console] — Пишет текст в стандартный вывод без перевода строки. Срез: 6a.
- proc (console) `println(text: Text)` [effects console] — Пишет текст в стандартный вывод с переводом строки. Срез: 6a.
- proc (console) `println_int(value: Integer)` [effects console] — Печатает точное целое с переводом строки. Срез: 6a.
- proc (console) `println_bool(value: Bool)` [effects console] — Печатает true или false с переводом строки. Срез: 6a.
### Файлы
- proc (file) `read_file(path: Text) -> Text` [effects file] — Читает файл целиком как UTF-8 текст. Срез: 6a. Ограничения: Ошибка чтения завершает программу кодом 4.
- proc (file) `write_file(path: Text, text: Text)` [effects file] — Записывает UTF-8 текст в файл. Срез: 6a. Ограничения: Ошибка записи завершает программу кодом 4.
### Часы
- proc (clock) `now_ms() -> Integer` [effects clock] — Текущее монотонное время в миллисекундах. Срез: 6a. Контракты: `result >= 0`. Ограничения: Монотонность последовательных вызовов проверяется рантайм-тестами и аксиомами контракта, а не отдельным SMT-доказательством.
- proc (clock) `sleep_ms(ms: Integer)` [effects clock] — Ожидание заданного числа миллисекунд. Срез: 6a. Контракты: `ms >= 0`.
### Случайность
- proc (random) `random_bounded(bound: Integer) -> Integer` [effects random] — Ограниченное случайное целое в [0, bound). Срез: 6a. Контракты: `bound > 0`, `0 <= result < bound`. Ограничения: Для воспроизводимости используется AXIOM_RANDOM_SEED.
### Планировщик
- proc (scheduler) `scheduler_new() -> Integer` [effects scheduler] — Создаёт детерминированный планировщик одноразовых таймеров. Срез: 6a. Контракты: `result > 0`.
- proc (scheduler) `scheduler_schedule(handle: Integer, event_id: Integer, due_ms: Integer, payload: Text) -> Bool` [effects scheduler] — Планирует событие; повторное планирование того же event_id возвращает false. Срез: 6a. Контракты: `handle > 0`, `event_id > 0`, `due_ms >= 0`.
- proc (scheduler) `scheduler_cancel(handle: Integer, event_id: Integer) -> Bool` [effects scheduler] — Снимает запланированное событие и сообщает, было ли оно запланировано. Срез: 6a. Контракты: `handle > 0`, `event_id > 0`.
- proc (scheduler) `scheduler_next_due(handle: Integer, now_ms: Integer) -> Option<Integer>` [effects scheduler] — Возвращает минимальный по (due_ms, event_id) идентификатор среди созревших событий. Срез: 6a. Контракты: `handle > 0`, `now_ms >= 0`.
- proc (scheduler) `scheduler_take(handle: Integer, event_id: Integer) -> Option<Text>` [effects scheduler] — Извлекает payload события; отсутствующее событие даёт None. Срез: 6a. Контракты: `handle > 0`, `event_id > 0`.
### Асинхронность
- proc (async) `channel_new() -> Channel<T>` [effects async] — Создаёт типизированный канал FIFO; элемент T задаётся контекстом типа. Срез: 6c. Ограничения: T-элемент глубоко копируется при передаче между задачами.
- proc (async) `channel_send(ch: Channel<T>, value: T)` [effects async] — Отправляет значение в канал; буферизованные каналы не блокируют отправку. Срез: 6c. Ограничения: Отправка в закрытый канал — отказ среды исполнения (код 4).
- proc (async) `channel_recv(ch: Channel<T>) -> Option<T>` [effects async] — Ожидает значение из канала; None означает закрытый пустой канал или отмену задачи. Срез: 6a. Ограничения: Блокирующая точка кооперативного планировщика.
- proc (async) `channel_try_recv(ch: Channel<T>) -> Option<T>` [effects async] — Неблокирующее извлечение значения из канала; None если очередь пуста. Срез: 6c. Ограничения: Проверить закрытие канала можно через channel_is_closed.
- proc (async) `channel_close(ch: Channel<T>)` [effects async] — Закрывает канал; получатели дочитывают очередь и получают None. Срез: 6c.
- proc (async) `channel_is_closed(ch: Channel<T>) -> Bool` [effects async] — Сообщает, закрыт ли канал. Срез: 6c.
- proc (async) `select_recv(channels: List<Channel<T>>, timeout_ms: Integer) -> Option<T>` [effects async] — Ждёт первое значение из любого канала списка в порядке индексов; None при тайм-ауте или когда все каналы закрыты. Срез: 6c. Контракты: `timeout_ms >= -1; -1 ждёт без тайм-аута`. Ограничения: Тайм-аут не отменяет другие задачи.
- proc (async) `await(task: Task<T>) -> Option<T>` [effects async] — Ожидает завершения задачи; Some(result) или None для отменённой задачи. Срез: 6c. Ограничения: Освобождает ресурсы задачи; повторный await того же handle — отказ среды исполнения.
- proc (async) `await_timeout(task: Task<T>, timeout_ms: Integer) -> Option<T>` [effects async] — Ожидает завершения задачи с тайм-аутом; None при тайм-ауте или отменённой задаче. Срез: 6c. Контракты: `timeout_ms >= -1; -1 ждёт без тайм-аута`. Ограничения: Тайм-аут не отменяет задачу и не освобождает её handle.
- proc (async) `cancel(task: Task<T>)` [effects async] — Запрашивает кооперативную отмену задачи и всех её дочерних задач. Срез: 6c. Ограничения: Идемпотентна; задача завершается на ближайшей точке приостановки или проверки отмены.
- proc (async) `task_cancelled() -> Bool` [effects async] — Сообщает, запрошена ли отмена текущей задачи. Срез: 6c.

## 7. Подводные камни и границы доверия

- `json_parse`/`json_encode`, операции `Text`/`List`/`Map` и часть арифметики коллекций аксиоматизированы в SMT, а не доказаны из нативной реализации; конкретное поведение обеспечивает рантайм и тесты.
- JSON-числа в текущем срезе только целые; равенство и сравнение `List`/`Map`/`Json` не поддерживаются (используйте явные операции и `match`); ключи `Map` — только `Bool`/`Integer`/`Text`; вложенные шаблоны `match` не поддерживаются.
- `Text` и срезы: `length` и индексы считаются в символах Unicode; срез массива `slice` — неизменяемый снимок. Равенство `Array`/`Slice` не поддерживается.
- `parse_int`, `parse_bool`, `json_parse` и файловые/консольные операции — доверенная часть рантайма; ошибка ввода-вывода завершает программу кодом 4, ошибка разбора возвращает `Result::Err`.
- Монотонность `now_ms()` проверяется рантайм-тестами, а не отдельным SMT-доказательством; `random_bounded` воспроизводим через `AXIOM_RANDOM_SEED`.
- Сертификаты Z3 пока не проверяются; ответы решателя входят в доверенную базу. `--no-synth` — совместимый синоним явного режима; автоматического синтеза тел нет.
- Не используйте недоказанные допущения: отказ SMT, тайм-аут и `unknown` блокируют сборку и не считаются доказательством. `compile --release` (срез E/S1) снимает только заранее доказанные проверки границ массивов; по умолчанию проверки остаются.
- Задачи среза 6c: `spawn p(args)` создаёт задачу-процедуру (до 8 аргументов, без массивов/срезов); процедура-цель не может объявлять `reads`/`modifies`, поэтому задачи не разделяют изменяемое состояние и общаются только через типизированные каналы `Channel<T>`. `await(task)`, `await_timeout(task, ms)`, `channel_recv(ch)` и `select_recv(channels, ms)` — кооперативные точки приостановки; отмена (`cancel`) кооперативная и проверяется в этих точках, а также после вызовов процедур и `sleep_ms`. Выход из процедуры (`scope_exit`) структурированно дожидается дочерних задач, а при отмене — отменяет и дожидается их. `Task<T>`/`Channel<T>` — непрозрачные дескрипторы: в SMT они имеют сорт `Int`, не сравниваются через `==` и не сериализуются в JSON; handle задачи действителен только внутри создавшей его области. Тогда как сетевой эффект `network` и пользовательские провайдеры (P5) остаются в плане; в справочнике описано только то, что реально есть в компиляторе.

## 8. Примеры

### Чистая точка входа (`examples/max.ax`)

```axiom
entry fn max(a: Integer, b: Integer) -> Integer
    ensure result >= a
    ensure result >= b
    ensure result in {a, b}
    body if a >= b then a else b
```

### Запись с инвариантом, перечисление и `match` (`examples/accounts.ax`)

```axiom
// Bank account with an invariant, an operation enum and exhaustive match.

record Account {
    balance: Integer,
    owner: Integer,
    invariant balance >= 0
}

enum Operation {
    Deposit(Integer),
    Withdraw(Integer)
}

proc apply(acc: Account, op: Operation) -> Account
    require acc.balance >= 0
    require match op {
        Deposit(amount) => amount >= 0,
        Withdraw(amount) => amount <= acc.balance
    }
    ensure result.owner == acc.owner
    ensure result.balance == match op {
        Deposit(amount) => acc.balance + amount,
        Withdraw(amount) => acc.balance - amount
    }
{
    return match op {
        Deposit(amount) => Account { balance: acc.balance + amount, owner: acc.owner },
        Withdraw(amount) => Account { balance: acc.balance - amount, owner: acc.owner }
    };
}

entry proc run(balance: Integer, owner: Integer, kind: Integer, amount: Integer) -> Integer
    require balance >= 0
    require kind == 0 or kind == 1
    require kind == 0 ==> amount >= 0
    require kind == 1 ==> amount <= balance
    ensure result >= 0
{
    let acc: Account = Account { balance: balance, owner: owner };
    let op: Operation = if kind == 0
        then Operation::Deposit(amount)
        else Operation::Withdraw(amount);
    let next: Account = call apply(acc, op);
    return next.balance;
}
```

### Процедура с эффектом `console` и `match`

```axiom
proc announce(value: Option<Integer>)
    effects console
    ensure true
{
    let text: Text = match value {
        Some(n) => int_to_text(n),
        None => "none"
    };
    call println(text);
}
```

Больше примеров: `examples/stream_commands.ax`, `examples/protocol_data.ax`, `examples/bank_events.ax`, `examples/stage6c_concurrency.ax`, `examples/modules/main.ax`.

## 9. Сначала поиск существующего

Перед написанием любого helper'а (даже маленького) проверьте, нет ли готового:

1. `axiom guide builtins` или `axiom map --sig 'Text.*'` — точные сигнатуры встроенных функций (офлайн, без Z3).
2. `axiom show --docs SYM` — описание, ограничения и срез символа; `axiom map PATH --outline` — объявления проекта.
3. `axiom search <kw>` (офлайн-поиск по встроенным/std/проекту) появится в срезе G5; до него используйте `axiom map --sig`/`--kind`.

В стандартной библиотеке уже есть `Text`/`List`/`Map`/`Option`/`Result`/JSON/файлы/консоль/часы/случайность/планировщик; переписывать их в проекте не нужно.
