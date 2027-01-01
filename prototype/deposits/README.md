# Прототип депозитов на AxiomForge: предметная программа без блокировок и outbox

Главный принцип: **в программе на AxiomForge нет ни версий, ни оптимистичных
блокировок, ни `expected_version`, ни конфликтов, ни outbox, ни повторов, ни
Kafka.** Прикладной код описывает только предметную область:

- состояние депозита и его инварианты;
- команды (`TopUp`, `Withdraw`, `Close`);
- переход `apply(deposit, command)`;
- наблюдаемый бизнес-эффект (`Effect::Opened/ToppedUp/Withdrawn/Closed`).

Всё, что относится к конкурентности и доставке, — ответственность платформы:
сериализация команд, атомарная запись состояния и эффекта, идемпотентность
повторных запросов, надёжная доставка эффектов во внешнюю систему, дедупликация
повторных доставок и проекция. В прототипе платформа использует транзакции
PostgreSQL (блокировку строки депозита на время команды), платформенный
транзакционный журнал эффектов (outbox-паттерн спрятан внутри рантайма) и
реальный Kafka. Программа об этих механизмах не знает.

## Программа `core.ax`

```text
record Deposit {
    owner: Integer,
    balance: Integer,
    status: Integer,
    invariant owner >= 0
    invariant balance >= 0
    invariant status == 0 or status == 1
    invariant status == 0 or balance == 0
}

enum Command { TopUp(Integer), Withdraw(Integer), Close }

enum Effect {
    Opened(Integer),
    ToppedUp(Integer),
    Withdrawn(Integer),
    Closed(Integer)
}

enum Outcome {
    Applied(Deposit, Effect),
    Rejected(Integer)
}
```

`open` создаёт активный депозит и объявляет эффект `Opened`. `apply` — тотальный
переход домена:

- при активном депозите и положительной сумме пополнение увеличивает баланс и
  объявляет `ToppedUp(amount)`;
- списание при достаточном балансе уменьшает баланс и объявляет
  `Withdrawn(amount)`, иначе возвращает доменный отказ `Rejected(2)`;
- закрытие обнуляет баланс, переводит депозит в закрытое состояние и объявляет
  `Closed(старый_баланс)`;
- после закрытия операции отклоняются (`Rejected(1)`), неположительная сумма —
  `Rejected(3)`.

Контракты `ensure match result { ... }` доказываются Z3 для всех допустимых
значений: успешный переход сохраняет владельца, неотрицательность баланса и
точное изменение баланса, а также связывает эффект с командой. `check` печатает:

```text
Deposit: verified record invariant
open: verified proc
apply: verified proc
main: verified proc
```

Скомпилированный бинарник `deposit_core` — нативный Linux ELF, собранный из
проверенного снимка исходника. Его протокол:

```text
deposit_core <kind> <owner> <balance> <status> <amount>
```

где `kind`: `0=open`, `1=topup`, `2=withdraw`, `3=close`;
`status`: `0=active`, `1=closed`. Ответ:

```text
APPLIED <balance> <status> <effect_kind> <effect_amount>
REJECTED <reason_code>
```

В протоколе нет версии, `expected_version`, `CONFLICT`, идентификатора outbox
или адреса Kafka. Платформа сама решает, что делать с объявленным `Effect`.

## Сервисный бинарник 6b.1 (`service.ax`)

Срез 6b.1 переносит предметную логику в сервисный обработчик
`prototype/deposits/service.ax` (состояние с инвариантами, события
`Open`/`TopUp`/`Withdraw`/`Close`, эффекты и контрактный `handle`), а проекцию —
в `prototype/deposits/projection.ax`. Компиляция выпускает нативные бинарники со
статически слинкованной библиотекой поддержки, без виртуальной машины и без
вызовов `extern proc`:

```powershell
cargo run -- compile prototype\deposits\service.ax --z3 .tools\bin\z3.exe --out deposit_service.exe
$env:AXIOM_SERVICE_DATA = "$PWD\deposit-service.json"
$env:AXIOM_SERVICE_ADDR = "127.0.0.1:8080"
.\deposit_service.exe api
```

HTTP-интерфейс (ключ — номер депозита, `op_id` — ключ идемпотентности):

```powershell
curl.exe -s -X POST http://127.0.0.1:8080/invoke `
  -H "Content-Type: application/json" `
  -d '{"key":1,"op_id":"open-1","event":{"Open":[7,1000]}}'
curl.exe -s -X POST http://127.0.0.1:8080/invoke `
  -H "Content-Type: application/json" `
  -d '{"key":1,"op_id":"topup-1","event":{"TopUp":[250]}}'
curl.exe -s http://127.0.0.1:8080/state/1
curl.exe -s http://127.0.0.1:8080/events
curl.exe -s http://127.0.0.1:8080/stats
```

`handle` возвращает `Transition { state, effects }`; эффекты `Opened(owner, amount)`,
`ToppedUp(owner, amount)`, `Withdrawn(owner, amount)`, `Closed(owner, balance)`
атомарно попадают в outbox вместе с новым состоянием и доставляются ролью
`publisher` в файл (`AXIOM_EFFECT_SINK`), HTTP-приёмник или Kafka
(`kafka://deposit.events`). `Reply(Text)` — ответ без записи в outbox.
Идентификатор эффекта имеет вид `effect-DepositService-<key>-<seq>`.

Выбор хранилища: `AXIOM_SERVICE_BACKEND=file` (по умолчанию,
`AXIOM_SERVICE_DATA`) или `AXIOM_SERVICE_BACKEND=postgres` (`DATABASE_URL`,
`AXIOM_SERVICE_NAMESPACE`). PostgreSQL-backend ведёт агрегаты, идемпотентность
`operations`, outbox и счётчики в транзакциях с advisory-блокировкой на агрегат,
поэтому несколько реплик `api`, `publisher` и `consumer` могут работать с одной
БД. Роль `consumer` читает JSON-конверты из stdin, `consumer --kafka` читает
топик и дедуплицирует доставки по `effect_id`; `publisher` публикует эффекты
at-least-once, падение между отправкой и отметкой `SENT` даёт повтор, а не
потерю.

Проекция вынесена в проверяемый `projection.ax` (`DepositProjection`): её
consumer читает тот же Kafka-топик, применяет эффекты к `ProjectedDeposit` и
сходится с состоянием агрегата; обрабатывающая библиотека не содержит имён и
правил депозита. В compose-source/projection используют разные namespace
(`deposits_source`/`deposits_projection`).

Платформенные события объявляются в `Event` как `Timeout`, `Cancelled`, `Retry`,
`NetworkFailure`, `Duplicate` (без полей) и инъецируются через
`POST /platform` (`{"key": 1, "kind": "timeout", "delay_ms": 100}`); повторная
Kafka-доставка инъецирует `Duplicate`, если вариант объявлен. `/health`
показывает список объявленных `platform_events`, `/stats` — счётчики
`effects_pending`/`effects_sent`, `applied`/`replayed`, `delivery_failures`,
`consumer_deliveries`/`consumer_duplicates`/`consumer_processed` и метрики арен
шага.

### Быстрый файловый профиль (без PostgreSQL и Kafka)

Для быстрой проверки сервисного бинарника в прототипе добавлен отдельный
Docker-профиль `file`: тот же `service.ax` работает с `AXIOM_SERVICE_BACKEND=file`,
три процесса `api` делят один файл состояния через файловую блокировку
библиотеки поддержки, а `publisher` пишет доставленные эффекты в общий
`effects.jsonl`. PostgreSQL и Kafka для этого профиля не нужны.

```powershell
docker compose -f prototype\deposits\docker-compose.yml --profile file up -d --build `
  file-api1 file-api2 file-api3 file-publisher
docker compose -f prototype\deposits\docker-compose.yml --profile file run --rm loadtest-service
```

API файлового профиля доступны на `localhost:28181`, `28182`, `28183`;
состояние и журнал эффектов лежат в Docker-томе
`axiom-deposits_deposit-service-file` (`/data/deposit-store.json` и
`/data/effects.jsonl`). `loadtest-service` (`loadtest_service.py`) проверяет
конкурентные списания через три реплики, дубликаты `op_id`, двойное списание,
закрытие депозита, одинаковое состояние во всех репликах, доставку всех
`Effect` в файл-приёмник и воспроизведение потока эффектов в итоговое
состояние. Успешный прогон печатает `ALL CHECKS PASSED`.

Остановить файловый профиль без остановки остальных сервисов проекта:

```powershell
docker compose -f prototype\deposits\docker-compose.yml --profile file stop `
  file-api1 file-api2 file-api3 file-publisher
```

Файловый backend предназначен для одного хоста (файловая блокировка не
координирует реплики между машинами); для нескольких хостов и полноценной
Kafka-доставки используется профиль по умолчанию с PostgreSQL/Kafka выше.

Сквозной стенд и проверка (PostgreSQL + Kafka + три реплики `api` + publisher +
projection consumer + projection-api):

```powershell
docker compose -f prototype\deposits\docker-compose.yml up -d --build
docker compose -f prototype\deposits\docker-compose.yml --profile tools run --rm loadtest
```

Успешный прогон печатает `ALL CHECKS PASSED`. Старый `platform-rs` остаётся в
репозитории как эталон и в новый образ не входит; `schema.sql` нужен только ему.

Интеграционные тесты PostgreSQL/Kafka/проекции из `tests/stage6b1.rs` помечены
`#[ignore]`; для них поднимаются только хранилища и задаются адреса:

```powershell
docker compose -f prototype\deposits\docker-compose.yml up -d --wait postgres kafka
$env:AXIOM_TEST_POSTGRES_URL = "postgresql://deposit:deposit@127.0.0.1:25432/deposits"
$env:AXIOM_TEST_KAFKA_BOOTSTRAP = "127.0.0.1:29092"
$env:AXIOM_Z3 = "$PWD\.tools\bin\z3.exe"
cargo test --locked --test stage6b1 -- --ignored --test-threads=1
```

То же выполняет CI-джоба `Linux / PostgreSQL + Kafka` в
`.github/workflows/verify.yml`; обычный `cargo test` эти тесты не запускает и
показывает их как `ignored`.

## Что делает платформа

Платформенный рантайм — нативный Rust-бинарник `deposit-platform`
(`prototype/deposits/platform-rs`), один и тот же для трёх ролей:
`deposit-platform api`, `deposit-platform publisher`, `deposit-platform consumer`.
В serving-path Python не используется; образ рантайма — `debian:bookworm-slim`
без интерпретатора Python.

| Компонент | Ответственность |
| --- | --- |
| `platform-rs/src/adapter.rs` (`api`) | HTTP, PostgreSQL, сериализация команд депозита через транзакцию и `SELECT ... FOR UPDATE`, идемпотентность по `op_id`, атомарная запись состояния и объявленного `Effect` в платформенный журнал `pending_effects` |
| `platform-rs/src/publisher.rs` (`publisher`) | доставка `pending_effects` в Kafka at-least-once; падение между отправкой и пометкой `SENT` даёт дубликат, а не потерю |
| `platform-rs/src/consumer.rs` (`consumer`) | Kafka consumer group, дедупликация по платформенному `event_id`, проекция `projected_deposits` |
| `platform-rs/src/common.rs` | общие настройки, вызов проверенного `deposit_core`, конверт события, ожидание таблиц и создание topic |
| `loadtest.py` | независимый конкурентный тест-харнесс (пока на Python; вне serving-path) |

Платформенные детали, которых нет в программе:

- `deposits.event_seq` — приватный счётчик платформы для упорядочивания событий
  одного депозита; он не используется как optimistic-lock токен и не входит в
  ответы API о состоянии депозита;
- `operations` — идемпотентность повторных HTTP-запросов по `op_id`;
- `pending_effects` — транзакционный журнал эффектов (внутри платформы это
  outbox-паттерн);
- `processed_events` и `projected_deposits` — дедупликация и проекция
  потребителя.

Клиентский API тоже не содержит версий и оптимистичных блокировок:

```text
POST /deposits                    {"owner": 7, "amount": 1000, "op_id": "open-1"}
POST /deposits/{id}/ops           {"op_id": "op-1", "kind": "withdraw", "amount": 100}
GET  /deposits/{id}
GET  /deposits/{id}/events
GET  /stats
```

Команда всегда применяется к актуальному состоянию депозита; конкурентные
команды платформа выполняет последовательно. Повтор с тем же `op_id` возвращает
сохранённый ответ и не применяет эффект второй раз.

## Запуск в Docker

Из корня репозитория:

```powershell
docker compose -f prototype\deposits\docker-compose.yml up -d --build
```

Поднимаются PostgreSQL (`localhost:25432`), Apache Kafka 3.7 KRaft
(`localhost:29092`, topic `deposit.events`), три реплики API
(`localhost:28081`, `28082`, `28083`), `effect-publisher` и `effect-consumer`.
Первый build собирает компилятор AxiomForge в Linux-образе, проверяет `core.ax`
через Z3, компилирует нативный `deposit_core` и собирает платформенный
Rust-бинарник `deposit-platform`.

Конкурентная проверка:

```powershell
docker compose -f prototype\deposits\docker-compose.yml --profile tools run --rm loadtest
```

`loadtest.py` не отправляет версий и не повторяет запросы на конфликтах:

1. открывает депозит на 1000 и проверяет, что в состоянии и ответе нет полей
   версии/блокировки;
2. 24 одновременных списания по 10 — все применяются, баланс 760 (нет потерянных
   обновлений);
3. 60 параллельных пополнений/списаний — все применяются, баланс равен
   сериализованной истории;
4. 16 одновременных запросов с одним `op_id` — все получают один ответ, баланс
   меняется ровно один раз;
5. второй депозит на 150 и 20 одновременных списаний по 100 — ровно одно
   успешно, 19 отклонены программой как `insufficient_funds`, баланс 50 (нет
   двойного списания);
6. закрытие депозита и отклонение операции после закрытия;
7. все объявленные `Effect` доходят до Kafka, проекция совпадает с состоянием
   (`projection_mismatches = 0`), последовательности событий непрерывны;
8. поток событий независимо воспроизводится в то же конечное состояние;
9. повторная публикация события в Kafka дедуплицируется: счётчик дубликатов
   растёт, `processed_events` и проекция не меняются.

Успешный прогон заканчивается `ALL CHECKS PASSED`.

## Ручные запросы

```powershell
curl.exe -s -X POST http://localhost:28081/deposits `
  -H "Content-Type: application/json" `
  -d '{\"owner\":7,\"amount\":1000,\"op_id\":\"open-1\"}'

curl.exe -s -X POST http://localhost:28082/deposits/1/ops `
  -H "Content-Type: application/json" `
  -d '{\"op_id\":\"withdraw-1\",\"kind\":\"withdraw\",\"amount\":100}'

curl.exe -s http://localhost:28081/deposits/1
curl.exe -s http://localhost:28081/deposits/1/events
curl.exe -s http://localhost:28081/stats
```

Поля `/stats` о платформе: `effects_total`, `effects_pending`, `effects_sent`,
`processed_events`, `consumer_deliveries`, `consumer_duplicates`,
`projection_mismatches`, `sequence_effect_mismatches`,
`contiguous_sequence_mismatches`.

Остановить и очистить:

```powershell
docker compose -f prototype\deposits\docker-compose.yml down -v
```

## Проверка ядра на Windows (без Docker)

```powershell
cargo run -- check prototype\deposits\core.ax --z3 .tools\bin\z3.exe --no-synth
cargo run -- compile prototype\deposits\core.ax --z3 .tools\bin\z3.exe --no-synth --out deposit_core.exe
.\deposit_core.exe 0 7 0 0 1000
.\deposit_core.exe 1 7 1000 0 250
```

## Изменения в компиляторе для Linux-сборки

Чтобы проверять и компилировать программу внутри Docker, добавлены две
платформенные ветки, не меняющие Windows-поведение:

- `src/worker.rs` — на Linux ограничение памяти воркера ставится через
  `setrlimit(RLIMIT_AS)` в дочернем процессе перед `exec`;
- `src/codegen.rs` — на Linux рантайм линкуется как non-PIE ELF
  (`relocation-model=static`).

## Границы гарантий

- Язык отвечает за инварианты домена, тотальный переход и корректность
  объявленных эффектов; платформа — за сериализацию конкурентных команд,
  атомарность «состояние + эффект», идемпотентность и доставку. В прототипе
  платформа реализована как нативный Rust-рантайм поверх PostgreSQL/Kafka и
  является доверенной базой.
- Python остался только в независимом тест-харнессе `loadtest.py` (отдельный
  образ `Dockerfile.loadtest`), не входит в serving-path и может быть перенесён
  на Rust следующим шагом.
- Один узел Kafka и PostgreSQL, эфемерные данные при `down -v`.
- `loadtest` — демонстрационный, а не промышленный нагрузочный тест.
- Проверка сертификатов Z3 и независимая проверка машинного кода, как и в
  остальном AxiomForge, пока не входят в гарантии.
