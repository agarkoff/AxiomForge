# Достаточно ли языка AxiomForge для социального адаптера

Проверено после обновления языка от 01.01.2027 (`Bytes`/HTTP/URL-кодеки, `Set`,
расширенные `List`/`Map`, структурное равенство/порядок, `Json::Decimal`,
`network`, `async`/задачи/каналы, `axiom search` и др.).

Краткий ответ: **для доменного автомата и разбора сообщений языка уже почти
достаточно; для полноценного `retail-social-adapter` по-прежнему не хватает
сервисного рантайма и части инфраструктурных возможностей.** Языковые пробелы
из прошлого отчёта в основном закрыты, но:

- **главный блокер остался прежним** — сервисный ABI/рантайм (один агрегат на
  ключ, своя схема БД, один Kafka-топик без заголовков/группы, один sink
  эффектов, нет cron/ShedLock/ретраев/outbox-задач, нет HTTP/S3-эффектов в
  сервисе);
- в языке остались точечные пробелы: настенное время/даты/таймзоны, UUID,
  крипто-хэши, `replace`/регистр текста, байтовый доступ к `Bytes` и т.п.;
- появились ограничения проверяльщика/инструментов на реальном коде адаптера
  (см. §4): `axiom test` падает с переполнением стека на разборе JSON-заявления,
  `axiom compile` падает на длинной цепочке `or` в одном выражении (обход —
  разбить на helper-функции), разбор JSON в сервисе не проходит по памяти/бюджету
  воркера при импорте в сервис.

Ниже — что проверялось и что осталось.

## 1. Что должно выдержать сравнение

- **Kotlin-интеграция адаптера:** 23 файла `*IntegrationTest.kt` (142
  `@Test`/`@ParameterizedTest`). Это Spring Boot white-box тесты: поднимают
  приложение адаптера в своём процессе, используют Testcontainers (PostgreSQL
  17, Kafka 3.7), напрямую проверяют таблицы `application`, `outbox`,
  `dead_letter`, бины `OutboxService`/`ApplicationRepository`, логи
  `RouterKafkaConsumer`, `stacktrace` исключений и Actuator/JVM-метрики.
- **Реальные гонки эмулятора:** 50 скриптов `races/NN-*.ps1`, 239 проверок
  `Check`: Kafka, PostgreSQL, MinIO S3, HTTP-хранилище Комплаенса, два
  экземпляра адаптера, `kill -9`, заморозка Kafka, триггеры задержки в БД.
- **Нагрузочное сравнение:** честно только после прохождения обоими
  вариантами одного сквозного контракта эмулятора.

## 2. Что уже подтверждено прототипом

- `core.ax` — проверенная Z3 доменная модель заявки (статусы
  `ApplicationStatus`, приём/валидация заявления, тикеты
  `106/19/206/0/4/3/ACCOUNT_DETAILS`, договор банка, подписанный договор,
  отказ от подписания, бизнес-отказ, открытие вклада, реквизиты и ответ ЕПГУ,
  закрытие вклада `DEPOSIT_ACCOUNT_INFO`, дубли и «ранние» сообщения,
  взаимное исключение подписи и отказа). Компилируется в нативный сервис
  `SocialAdapterCore` и проверяется `smoke_test.py` через HTTP `/invoke`.
- `filesignatures.ax` — проверка сигнатур `%PDF-` и PKCS#7/CMS `signedData`
  по байтам (`Bytes`, `bytes_to_hex`, `slice`, `text_index_of`) с тестами
  `axiom test` (2 теста, 7 утверждений, зелёные).
- `application.ax` — разбор и валидация реального JSON-контракта
  `application-open-request` эмулятора (`clientId`, `orderId`, `subjects`,
  `person`, СНИЛС из 11 цифр, `birthdayMsk`, `whatKindAgreement`). Проверено
  `axiom check` с бюджетом ~2 минуты; см. §4 про `axiom test` и импорт в сервис.

## 3. Что ещё не хватает

### 3.1. Язык и стандартная библиотека (остаток)

Закрыто обновлением: `Bytes` + hex/base64/percent/UTF-8, HTTP/URL-кодеки,
`Json::Decimal` и канонический `json_encode`, структурное равенство и порядок
составных типов, `Set`, `map_keys/map_values/map_remove/map_merge`, расширенные
`List` (`sort`, `slice`, `contains`, `insert`, `remove`, `reverse`),
`network_request`/`network_retry` с частичными отказами и идемпотентностью,
`spawn`/каналы/`await`/`select_recv`/отмена, `axiom search`.

Осталось:

| Требование адаптера | Чего ещё нет |
| --- | --- |
| Даты/время: `orderTimestamp`, `signContractDate`, `LocalDate`, `ZoneOffset.UTC`, `Europe/Moscow`, `truncatedTo(MILLIS)`, `now()` для `created_at/updated_at` | Есть только монотонные `now_ms()`. Нет настенных часов/epoch, календаря, таймзон, разбора/форматирования ISO-дат, арифметики/сравнения дат. В прототипе даты идут непрозрачным `Text` |
| UUID: генерация `applicationId`, проверка `UUID.fromString(messageId)` в `SendDepositAccountInfoService` | Нет UUID/случайных байт/форматирования UUID; `random_bounded` даёт только целое |
| Криптография/хэши: потенциальные проверки подписи, SHA-256 для ключей/идемпотентности | Нет `sha256`/HMAC/подписи. (Проверка `%PDF-` и OID сделана на `Bytes`/hex и проходит) |
| Текст: `equals(ignoreCase=true)` для `techCode`, `replace`, `to_lower/to_upper`, `isBlank` с Unicode-пробелами, регулярки | Есть `trim`, `text_index_of`, `split/join`. В `application.ax` `isBlank` заменён на точное сравнение с `""` (пробельные строки не отсекаются); проверка `techCode` регистрозависима |
| `Bytes`: доступ к байту по индексу, сравнение/порядок байтов, разбор hex в число | Есть `length/slice/concat/==` и `bytes_to_hex`/`bytes_from_hex`. В `filesignatures.ax` значение байта длины вычисляется через hex и `text_index_of` — работает, но громоздко |
| `Set`: равенство/объединение/пересечение/разность/обход/преобразование из `List` | Есть только `set_empty/insert/remove/contains/size`; элементы только скаляры. Для большинства задач адаптера `Set` пока не нужен, но полноценных операций нет |
| Синтаксис разбора сообщений | Вложенные шаблоны `match` и блочные ветки `{ let ... }` по-прежнему не поддерживаются; из-за этого разбор JSON в `application.ax` разбит на 9 маленьких функций |

### 3.2. Сервисный ABI и библиотека поддержки — главный блокер

Обновление языка не меняло `src/service_runtime.rs`, `src/service_pg.rs`,
`src/service_kafka.rs`: модель сервиса по-прежнему односостояние на ключ +
один outbox + один Kafka-топик.

| Требование адаптера | Что есть в AxiomForge | Чего не хватает |
| --- | --- | --- |
| Несколько сущностей в одной транзакции: `application` + `outbox` (11 типов событий, `correlation_id`, `AWAITING_RESPONSE/FAILURE/SUCCESS`) + `dead_letter` + `shedlock` | Один агрегат на ключ, таблицы `axiom_<namespace>_*`, атомарность в рамках одного агрегата | Нет нескольких агрегатов/связей в транзакции, выборки outbox по всем заявкам, уникального `correlation_id` и статусов outbox адаптера |
| Схема БД адаптера: enum `application_status`, колонки `application`, `outbox` (`event_type`, `payload JSONB`, `failed_attempts`, `next_attempt_at`, `last_error`, `updated_at`), `dead_letter` (`raw_value`, `topic`, `headers JSONB`, `stacktrace`), `shedlock` | Runtime создаёт только свои таблицы; SQL/имена таблиц в язык не входят | Нет платформенного отображения состояния/эффектов на схему адаптера. Kotlin-тесты и гонки читают эти таблицы SQL напрямую |
| Kafka: consumer group читает 5 топиков, маршрутизация по заголовку `message-type`; отправка в 4 топика с ключом (`clientId`/`orderId`) и заголовком `x-target` | Consumer читает один `KAFKA_TOPIC` с начала без группы/оффсетов/заголовков; publisher пишет в один `AXIOM_EFFECT_SINK=kafka://<топик>` свой конверт | Нет группы/оффсетов, нескольких топиков, заголовков, ключей, маршрутизации по типу, дед-леттера и ретраев Kafka-сообщений, публикации в разные топики |
| Внешние вызовы: HTTP-хранилище Комплаенса (`presign-urls`, `upload`, `download`), S3/MinIO, проверка PDF/ASN.1 | В языке есть эффект `network` (HTTP/1.1 без TLS) и HTTP-кодеки, но **только для `entry`-программ**. Сервисный `handle` обязан быть чистым: эффекты — значения-данные; рантайм понимает только `Reply`/`HttpReply`, всё остальное кладёт в один outbox | Нет доставки эффектов-запросов во внешние сервисы и возврата ответов/ошибок в `handle` событиями; нет S3-клиента; нет TLS; сервисный рантайм не использует `network` |
| Расписания, ретраи, ShedLock: 11 cron-задач outbox, backoff `initial * multiplier^(n-1)` до `max-attempts`, lease-блокировки, `AWAITING_RESPONSE` до тикета, повтор после `kill -9`, истечение блокировки при замороженной Kafka | Простой publisher «взять pending → отправить → пометить SENT»; платформенные события-заглушки `Timeout/Cancelled/Retry/NetworkFailure/Duplicate` | Нет cron/периодических задач, распределённых lease-блокировок, per-event-type политик ретраев и `next_attempt_at`, `failed_attempts`, dead-letter очереди с исходным Kafka-сообщением и stacktrace, многоконсюмерной обработки дублей тикетов |
| Несколько экземпляров: 60 тикетов × 6 копий, два адаптера, ShedLock lock expiry, дубликаты не выжигают попытки | PostgreSQL backend с advisory-lock на агрегат; consumer читает с начала | Нет корректной consumer group семантики/фиксации offset и координации cron-задач; нет семантики гонок 04–06 |
| Наблюдаемость: `/monitor/health/readiness`, `/monitor/prometheus` с `jvm_memory_used_bytes`, management-порт 8090; логи/`stacktrace` `InvalidApplicationException` в `dead_letter` | Свой `/health`, `/stats`; нативный бинарник не JVM | `ApplicationSmokeTest` проверяет `jvm_memory_used_bytes`; подделывать JVM-метрику бессмысленно, Kotlin-тесты требуют отдельного чёрно-белого контрактного набора |

### 3.3. Почему Kotlin-тесты нельзя «просто прогнать» против бинарника

`@SpringBootTest` поднимает сам Kotlin-адаптер и его бины; тесты используют
`@Autowired NamedParameterJdbcTemplate`, `OutboxService`, `FakeComplianceStorage`,
проверяют `CapturedOutput` и конкретные классы исключений. Это внутренний
white-box-контур Kotlin-реализации. Для AxiomForge нужен отдельный
чёрно-белый набор сценариев по Kafka/PostgreSQL/S3/HTTP (его пока нет), а
гонки эмулятора уже чёрно-белые, но требуют всей инфраструктуры из §3.2.

## 4. Новые ограничения проверяльщика/инструментов (найдены на прототипе)

1. **`axiom compile` и глубина выражения.** `core.ax` с длинной цепочкой
   `s.status == ... or ...` (17 условий в одном выражении `accept_agreement`)
   падал при компиляции с переполнением стека (`thread 'main' has overflowed
   its stack`) уже после успешной проверки `handle`. Обход: вынести условия в
   `is_post_agreement_status` из четырёх helper-функций. После обхода
   компиляция проходит (~34 с).
2. **`axiom test` на `application.ax`.** Семантический запуск тестов падает с
   переполнением стека на графе вызовов `Result<ParsedApplication, Text>` +
   `Json` (тот же граф проверен через `axiom check`). `filesignatures.ax`
   проходит `axiom test` нормально.
3. **SMT-бюджет и память.** `axiom check application.ax` с 9 helper-функциями
   разбора JSON занимает ~2 минуты при `--time-ms 180000` (в основном
   definedness/матчи по `Json`). Попытка импортировать `application` в
   `core.ax` и скомпилировать сервис упёрлась в лимит памяти воркера 256 МиБ
   (`memory allocation failed`) после ~288 с при бюджете 300 с. Для больших
   JSON-контрактов нужна декомпозиция/упрощение VC или увеличение лимитов
   (без потери надёжности proof-пути).
4. **`Bytes` без индексации/порядка** — в `filesignatures.ax` пришлось
   переводить байты в hex и читать полубайты через `text_index_of`; работает,
   но для бинарных протоколов/подписей неудобно.

## 5. Что сделано в прототипе

- `core.ax` — доменный автомат заявки; проверен и скомпилирован в
  `SocialAdapterCore`, `smoke_test.py` проходит (`SOCIAL CORE SMOKE PASSED`).
- `filesignatures.ax` — `is_pdf`/`is_pkcs7_signature`; `axiom test`: 2/2.
- `application.ax` — разбор/валидация `application-open-request` JSON;
  `axiom check` проходит с бюджетом 180 с.
- **Не сделано:** подключение к эмулятору, гонки, Kotlin-интеграция,
  нагрузочное сравнение — из-за блокеров §3.2/§3.3. Это по-прежнему только
  прототип доменного ядра/парсеров, не сервис адаптера.

## 6. Что нужно дальше (краткий план)

1. Платформенный слой: схема `application/outbox/dead_letter/shedlock`,
   транзакционные операции «заявка + outbox», выборка outbox по типу/статусу,
   `correlation_id`, ретраи/`next_attempt_at`/`failed_attempts`, lease-блокировки
   cron-задач, dead-letter с исходным сообщением.
2. Сервисный ABI v2: несколько сущностей/связей; эффекты с адресацией (топик,
   ключ, заголовки; HTTP/S3-запрос) и события-ответы/ошибки; расписания и
   политики ретраев декларативно; идемпотентность входящих по Kafka
   `(topic, partition, offset)` и доменным ключам.
3. Kafka-адаптер: consumer group с оффсетами, несколько топиков, заголовки,
   ключи, retry/dead-letter; producer в несколько топиков с ключами/заголовками.
4. Язык: настенное время/даты/таймзоны, UUID, хэши, `replace`/регистр,
   доступ к байтам `Bytes`, операции `Set`, вложенные шаблоны/блочные ветки
   `match`; устранить переполнение стека в `compile`/`test` и оптимизировать
   SMT-VC для `Json`-разбора.
5. Чёрно-белый контрактный набор из Kotlin-сценариев и переключение стенда
   эмулятора на контейнер с AxiomForge; затем 50 гонок и нагрузочное сравнение.
