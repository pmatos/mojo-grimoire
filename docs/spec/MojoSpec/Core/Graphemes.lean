import VersoManual
import MojoGrimoire.Core.Graphemes
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Grapheme clusters" =>

:::moduleDocs
:::

A text is a sequence of bytes, a sequence of codepoints and a sequence of
grapheme clusters. A cluster is one or more codepoints that a reader takes
for one character.

:::readable MojoGrimoire.Core.ClusterClass MojoGrimoire.Core.clusterRanges MojoGrimoire.Core.clusterClass
*Definition: the classes of codepoints.* Each codepoint has one class, which
says how it joins with its neighbours. The syllables of Hangul are the
codepoints from `U+AC00` to `U+D7A3`. The first of each 28 is open, so it ends
in a vowel. A codepoint in no table joins with nothing before it.
:::

:::readable MojoGrimoire.Core.ClusterEnd MojoGrimoire.Core.ClusterEnd.takes MojoGrimoire.Core.ClusterEnd.add
*Rule: which codepoints join.* Two neighbours $`a` and $`b` are in one cluster in
these cases, and in no others.

- $`a` is a carriage return and $`b` a newline. Other controls join with nothing.
- $`b` extends what is before it, is a joiner or a spacing mark, or $`a` is a
  prefix.
- They are parts of a syllable of Hangul in the order lead, vowel, tail, each
  of which may be repeated.
- Both are flags, and the number of flags in the cluster up to $`a` is odd. So
  flags form pairs.
- $`b` is a picture and $`a` a joiner, after a picture and codepoints that extend
  it.
- $`b` is a consonant, and the cluster ends with a consonant and codepoints that
  extend it, with a linker among them.
:::

:::readable MojoGrimoire.Core.clustersFrom MojoGrimoire.Core.graphemes
*Definition: the clusters of a text.* Split the text between any two neighbours
that do not join. For example, `e` with a combining accent is one
cluster, `\r\n` is one, and four flags are two.
:::

```pins
MojoGrimoire.Core.ClusterClass 7105937974980514009

MojoGrimoire.Core.clusterRanges 6296445311539906100

MojoGrimoire.Core.clusterClass 1403094250811904485

MojoGrimoire.Core.ClusterEnd 1352062780285751418

MojoGrimoire.Core.ClusterEnd.takes 732653918397862353

MojoGrimoire.Core.ClusterEnd.add 7835279045222754739

MojoGrimoire.Core.clustersFrom 5599469675632679487

MojoGrimoire.Core.graphemes 12057619547725321457
```
