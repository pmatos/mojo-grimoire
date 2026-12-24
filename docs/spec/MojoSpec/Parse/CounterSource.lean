import VersoManual
import MojoGrimoire.Parse.CounterSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The methods of counters" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.countedSource
*Definition: a key with its count.* `CountTuple[K]` holds a copy of a key and
its count. `t[0]` is a copy of the key and `t[1]` the count, each as a
`Variant[K, Int]`.
:::

:::readable MojoGrimoire.Parse.counterSource
*Rule: what every counter has.* A counter is a dictionary from its keys to
`Int`, with these differences.

- `c[k]` is the count of $`k`, and 0 where $`k` is no key. It is a copy, to
  which nothing can refer. `c[k] = n` stores a copy of $`k` with $`n`.
- `Counter(xs)` counts the elements of a list, and `Counter[K].fromkeys(xs, n)`
  gives each of them the count $`n`.
- `c.update(d)` adds the counts of $`d` and `c.subtract(d)` takes them away. A
  count may become 0 or less, and its key stays.
- `c + d`, `c - d`, `c | d` (the greater count), `c & d` (the smaller), `+c` and
  `-c` give a new counter, which leaves out every key whose count is 0 or less, but for
  `&`, which keeps it.
- `c += d` and `c -= d` change $`c`, and then go through as many keys as
  *are left* at each step, so some keys with a count of 0 or less stay. `c &= d` goes
  through them in the same way.
- `==`, `le`, `lt`, `ge` and `gt` compare the count of every key, where a key
  that is missing counts 0. The four last ask it only of the keys of the
  counter on the left side of the comparison that they make.
- `c.total()` is the sum of the counts, `c.elements()` a list of each key as
  often as its count says, and `c.most_common(n)` the $`n` keys with the
  greatest counts. Keys with equal counts keep the order in which they were stored first.
- `c.popitem()` takes out the key that was stored last, with its count.
:::

:::readable MojoGrimoire.Parse.counterLiteralSource
*Rule: a counter of keys.* `Counter(a, b)` borrows the keys and counts a copy
of each.
:::

:::readable MojoGrimoire.Parse.writtenCounterSource
*Rule: writing a counter.* It is written like a dictionary, the greatest
count first.
:::

```pins

MojoGrimoire.Parse.countedSource 12472367453284335280

MojoGrimoire.Parse.counterSource 15514164913774874930

MojoGrimoire.Parse.counterLiteralSource 17437040209712016657

MojoGrimoire.Parse.writtenCounterSource 6583430486139686061
```
