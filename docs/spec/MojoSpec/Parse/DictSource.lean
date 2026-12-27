import VersoManual
import MojoGrimoire.Parse.DictSource
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "The methods of dictionaries" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.entrySource MojoGrimoire.Parse.endedEntrySource
*Definition: a pair.* A pair of a dictionary has the fields `key` and
`value`. `p^.reap_key()` and `p^.reap_value()` take one of them out and
destroy the other. The methods that end a pair are declared only in a program
that names `deinit_with` (`endedEntrySource`).
:::

:::readable MojoGrimoire.Parse.dictSource MojoGrimoire.Parse.endedDictSource
*Rule: what every dictionary has.* A key and its value move into a pair, and the pair into the
dictionary. A pair that is taken out moves once. When the
table is built anew, every pair in it moves twice, in the order of the slots.

- `d[k] = v` stores a pair. Where $`k` is a key already, the new key and
  value replace the old ones, and otherwise the pair goes to the slot that
  its hash gives. Room is made first.
- `d[k]` returns a reference to the value of $`k`, or raises
  `DictKeyError` when there is none. The reference has the origin of the values, so it ends when the dictionary
  changes, whichever key the change names. Its key and that of `d.pop(k)` are `ref`
  parameters, so that only some values convert to the type of the keys. `k in d` is
  `d.__contains__(k)`.
- `d.setdefault(k, x)` stores the pair only where $`k` is no key yet, and
  returns a reference to its value.
- `d.pop(k)` moves the value out and raises `DictKeyError` when there is none, where
  `d.pop(k, x)` gives $`x`. `d.popitem()` moves out the pair that was
  stored last, or raises `EmptyDictError`.
- `d.insert(k, v)` stores a pair and gives the old one of $`k`, if any.
- `d.clear()` destroys every pair and keeps the size of the table.
- `d^.deinit_with(f)` ends $`d` and calls `f(k, v)` with each pair, in the order of the
  places in the table. The key moves once and then the value. What `f` only borrows dies after its call, the value before the key.
- `Dict[K, V](capacity=n)` is empty, with a table for $`n` pairs.
- A loop that owns $`d` takes out the pair whose key was stored first, or
  only its key.
- `len(d)` is the number of pairs, and $`d` is true when it has one.
:::

:::readable MojoGrimoire.Parse.keywordDictSource MojoGrimoire.Parse.foundKeywordSource
*Rule: the dictionary of `**k`.* A `StringDict[V]` hashes its keys in a way of its own. It
has `find`, and no `get`.
:::

:::readable MojoGrimoire.Parse.lookedUpDictSource MojoGrimoire.Parse.copiedDictSource
*Rule: what copies the pairs.* `d.get(k)` and `d.find(k)` give an optional
copy of the value, and `d.get(k, x)` a copy or $`x`. `d.update(f)` and
`d |= f` store a copy of each pair of $`f` in the order in which they were stored, and
`d | f` does so in a copy of $`d`. A literal copies each key and value
twice: into a pair, which moves three times and lasts until the next one, and into the
dictionary.
:::

:::readable MojoGrimoire.Parse.equalDictSource MojoGrimoire.Parse.writtenDictSource
*Rule: comparing and writing.* Two dictionaries are equal when they have as
many pairs and each key of the first has an equal value in the second. A
dictionary is written as `{k: v, …}`, in the order in which its keys were first stored.
:::

```pins
MojoGrimoire.Parse.entrySource 13068891848783469381

MojoGrimoire.Parse.dictSource 9903717736637711486

MojoGrimoire.Parse.lookedUpDictSource 16379757800046545042

MojoGrimoire.Parse.copiedDictSource 8832443305175000008

MojoGrimoire.Parse.equalDictSource 14618251551728820555

MojoGrimoire.Parse.writtenDictSource 2367244883311065986

MojoGrimoire.Parse.keywordDictSource 13288030749277554300

MojoGrimoire.Parse.foundKeywordSource 310301676681757874

MojoGrimoire.Parse.endedEntrySource 14696635728470751627

MojoGrimoire.Parse.endedDictSource 14990447395708560305
```
