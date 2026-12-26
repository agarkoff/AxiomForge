# Демонстрация: баги обычного языка и проверка AxiomForge

Возьмём бинарный поиск. В обычном языке те же самые ошибки легко написать, и они проявляются только на части входов. В AxiomForge соответствующие варианты отклоняются до сборки, потому что нарушают обязательства доказательства.

## Обычный язык: Python

Файл [examples/bugs/binary_search_bugs.py](../examples/bugs/binary_search_bugs.py) содержит четыре реализации с типичными ошибками:

```powershell
python examples\bugs\binary_search_bugs.py
```

Вывод:

```text
skip_equal([1,2,2,2,3], 2) = -1
out_of_bounds([1,3], 5) raised IndexError: list index out of range
non_terminating([1,3], 5) = did not terminate within 100 steps
unsorted_input([2,3,1], 1) = -1
```

То есть обычный язык спокойно компилируется и запускается, а ошибки обнаруживаются только тестами или в продакшене:

| Ошибка | Что происходит в Python |
| --- | --- |
| `a[mid] <= key` вместо `<` | Пропускает равный ключ и возвращает `-1` |
| `hi = len(a)` и `while lo <= hi` | Выход за границу массива, `IndexError` |
| `lo = mid` вместо `mid + 1` | Бесконечный цикл при отсутствующем ключе |
| Нет предусловия «массив отсортирован» | На `[2,3,1]` не находит существующий ключ `1` |

В C/Java к этому добавляется классическое переполнение `mid = (lo + hi) / 2` на больших индексах.

## AxiomForge: те же ошибки отклоняются компилятором

В каталоге [examples/bugs](../examples/bugs) лежат четыре варианта `binary_search` с теми же ошибками. Проверка выполняется с Z3:

```powershell
cargo run -- check examples\bugs\binary_search_skip_equal.ax --z3 .tools\bin\z3.exe
cargo run -- check examples\bugs\binary_search_nonterminating.ax --z3 .tools\bin\z3.exe
cargo run -- check examples\bugs\binary_search_oob.ax --z3 .tools\bin\z3.exe
cargo run -- check examples\bugs\binary_search_unsorted.ax --z3 .tools\bin\z3.exe
```

Все четыре команды завершаются ошибкой с указанием нарушенного обязательства:

```text
binary_search_skip_equal.ax:
  counterexample: loop invariant preservation

binary_search_nonterminating.ax:
  counterexample: loop decreases strictly

binary_search_oob.ax:
  counterexample: if condition definedness: definedness

binary_search_unsorted.ax:
  counterexample: loop invariant preservation
```

Почему это невозможно в принятой программе:

- **Пропуск равного ключа** нарушает инвариант/постусловие — доказательство не проходит.
- **Выход за границу массива** нарушает обязательство `0 <= i < length(a)` для каждого чтения и записи.
- **Бесконечный цикл** нарушает строгое убывание `decreases`; цикл без доказанной меры завершения не принимается.
- **Работа на несортированном массиве** невозможна без доказанного `require sorted(a)`; без него не доказываются инварианты, а с ним точка входа проверяет сортировку и возвращает код 3.
- **Переполнение `mid`** невозможно: в семантике и рантайме AxiomForge целые точные, с автоматическим переходом к длинной арифметике; ширина регистра не меняет результат.

## Корректная версия

Корректный [examples/binary_search.ax](../examples/binary_search.ax) проходит проверку и собирается в автономный `.exe`:

```powershell
cargo run -- compile examples\binary_search.ax --z3 .tools\bin\z3.exe --out binary_search.exe
.\binary_search.exe "[1,3,5,8,13]" 8
```

Вывод:

```text
3
```

Несортированный ввод отклоняется ещё адаптером входа:

```powershell
.\binary_search.exe "[3,1,2]" 1
# error: precondition violated, код выхода 3
```

## Граница гарантии

Утверждение «ошибка невозможна» относится к принятой программе и её контрактам: доказательство выполняется относительно семантики языка и доверенной базы (проверяльщик условий, Z3, кодогенератор, рантайм). Если сам контракт описывает не то требование, компилятор этого не узнает — поэтому контракты и примеры должны проверяться человеком. Сертификаты Z3 и проверка машинного кода пока не входят в текущий срез.
