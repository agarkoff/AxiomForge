# Прототип социального адаптера (AxiomForge)

Исследовательский прототип доменного ядра и парсеров, а не полноценный
адаптер. Он показывает, что обновлённый язык AxiomForge (6a.2: `Bytes`, `Set`,
расширенные `List`/`Map`, `Json::Decimal`, структурное равенство; 6c:
`network`, `async`) уже выражает значительную часть логики
`retail-social-adapter`, и фиксирует оставшийся разрыв с сервисным рантаймом
и эмулятором.

- `core.ax` — проверенный автомат заявки: статусы `ApplicationStatus`,
  приём/валидация заявления, тикеты `106/19/206/0/4/3/ACCOUNT_DETAILS`,
  договор банка, подписанный договор, отказ от подписания, бизнес-отказ,
  открытие вклада, реквизиты и ответ ЕПГУ, закрытие вклада
  (`DEPOSIT_ACCOUNT_INFO`).
- `filesignatures.ax` — проверка `%PDF-` и PKCS#7/CMS `signedData` по `Bytes`
  (порт `FileSignatures.kt`), с тестами `axiom test`.
- `application.ax` — разбор/валидация JSON `application-open-request`
  (эмуляторный контракт заявления, СНИЛС, вид договора).
- `smoke_test.py` — запускает `SocialAdapterCore` с файловым backend и
  проверяет доменные сценарии через `POST /invoke`.
- `LANGUAGE-GAPS.md` — актуальный разбор достаточности языка и рантайма,
  включая новые ограничения проверяльщика и план закрытия разрывов.

## Проверка

```powershell
# Доменное ядро (проверка + нативный сервис + smoke)
cargo run -- compile prototype\social-adapter\core.ax `
  --z3 .tools\bin\z3.exe --time-ms 120000 --out prototype\social-adapter\social_core.exe
python prototype\social-adapter\smoke_test.py

# Сигнатуры файлов (Bytes)
cargo run -- test prototype\social-adapter\filesignatures.ax --format=text

# Разбор JSON заявления (нужен бюджет ~180 с)
cargo run -- check prototype\social-adapter\application.ax `
  --z3 .tools\bin\z3.exe --time-ms 180000
```

`core.ax` компилируется и `smoke_test.py` печатает `SOCIAL CORE SMOKE PASSED`;
`filesignatures.ax` — `2 passed`; `application.ax` проверяется `axiom check`.

## Границы прототипа

Прототип **не подключён** к Kafka/PostgreSQL/S3/HTTP-хранилищу эмулятора и не
проходит гонки `races/` и Kotlin-интеграционные тесты. Главные причины —
сервисный рантайм (один агрегат/один топик/схема таблиц) и отсутствие
cron/ShedLock/HTTP-эффектов в сервисе; подробности в `LANGUAGE-GAPS.md`.
Нагрузочное сравнение с Kotlin-адаптером не проводилось: без прохождения
общего контракта эмулятора сравнение было бы нечестным.
