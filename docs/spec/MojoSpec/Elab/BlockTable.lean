import VersoManual
import MojoGrimoire.Elab.BlockTable
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "First bindings of names" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Elab.BlockTable.Trie MojoGrimoire.Elab.BlockTable.Trie.child MojoGrimoire.Elab.BlockTable.Trie.replace MojoGrimoire.Elab.BlockTable.Trie.child_replace MojoGrimoire.Elab.BlockTable.Trie.get MojoGrimoire.Elab.BlockTable.Trie.put MojoGrimoire.Elab.BlockTable.Trie.get_put MojoGrimoire.Elab.BlockTable.Trie.get_empty
*Theorem.* Each name follows the bytes of its spelling. The empty
table has no answer. Adding a binding gives that answer for its
name and leaves the answers for every other name unchanged. This
also holds when one spelling is a prefix of another.
:::

:::readable MojoGrimoire.Elab.BlockTable.Entries MojoGrimoire.Elab.BlockTable.key MojoGrimoire.Elab.BlockTable.build MojoGrimoire.Elab.BlockTable.build_eq MojoGrimoire.Elab.BlockTable.Table MojoGrimoire.Elab.BlockTable.fresh MojoGrimoire.Elab.BlockTable.extend MojoGrimoire.Elab.BlockTable.sync MojoGrimoire.Elab.BlockTable.sync_entries MojoGrimoire.Elab.BlockTable.refresh
*Theorem.* Process a list of bindings from last to first. The
first occurrence of each name then determines its value. Prepending
a binding changes only that name. Replacing the list gives exactly
the bindings of the replacement, with the same priority rule.
:::

:::readable MojoGrimoire.Elab.BlockTable.find MojoGrimoire.Elab.BlockTable.find_eq MojoGrimoire.Elab.BlockTable.Cache MojoGrimoire.Elab.BlockTable.update MojoGrimoire.Elab.BlockTable.lookup MojoGrimoire.Elab.BlockTable.lookup_eq MojoGrimoire.Elab.BlockTable.seed MojoGrimoire.Elab.BlockTable.read MojoGrimoire.Elab.BlockTable.read_eq_lookup
*Theorem.* A table can supply an answer only for the list it
describes. In every case lookup returns the first matching value,
or no value when the name is absent.
:::

```pins


MojoGrimoire.Elab.BlockTable.Trie 7227961523947498350

MojoGrimoire.Elab.BlockTable.Trie.child 318384386670950688

MojoGrimoire.Elab.BlockTable.Trie.replace 4878029080065012185

MojoGrimoire.Elab.BlockTable.Trie.child_replace 2100543425461531970

MojoGrimoire.Elab.BlockTable.Trie.get 7576210663133234471

MojoGrimoire.Elab.BlockTable.Trie.put 8604583832722372669

MojoGrimoire.Elab.BlockTable.Trie.get_put 2858482540500760482

MojoGrimoire.Elab.BlockTable.Trie.get_empty 4495122623975722653

MojoGrimoire.Elab.BlockTable.Entries 13037682470131123816

MojoGrimoire.Elab.BlockTable.key 8349152755672606090

MojoGrimoire.Elab.BlockTable.build 12670720343335921428

MojoGrimoire.Elab.BlockTable.build_eq 5142777886948899305

MojoGrimoire.Elab.BlockTable.Table 15244559921918256227

MojoGrimoire.Elab.BlockTable.fresh 2072871923176796186

MojoGrimoire.Elab.BlockTable.extend 2719925096225154312

MojoGrimoire.Elab.BlockTable.sync 13700728017564195890

MojoGrimoire.Elab.BlockTable.sync_entries 6443008540411079396

MojoGrimoire.Elab.BlockTable.refresh 14249906570246218810

MojoGrimoire.Elab.BlockTable.find 10707565061569578459

MojoGrimoire.Elab.BlockTable.find_eq 1240738569503047162

MojoGrimoire.Elab.BlockTable.Cache 12033141085388353273

MojoGrimoire.Elab.BlockTable.update 12146632210487527180

MojoGrimoire.Elab.BlockTable.lookup 14413847208977385267

MojoGrimoire.Elab.BlockTable.lookup_eq 12316163577244993623

MojoGrimoire.Elab.BlockTable.seed 12846836195458320673

MojoGrimoire.Elab.BlockTable.read 6786734615247338369

MojoGrimoire.Elab.BlockTable.read_eq_lookup 15460393363239224247
```
