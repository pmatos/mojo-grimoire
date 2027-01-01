import MojoGrimoire.Core.TextLayout
import MojoGrimoire.Core.Equality

/-!
Tests of the layout of written text: which arguments are `sep` and `end`
(#1740).
-/

namespace MojoGrimoireTest.Core.TextLayout

open MojoGrimoire.Core

-- `print("a", end="!", sep="-", …)` keeps its arguments in the order of the text.
#guard (TextLayout.mk (some 3) (some 2) [] [] none none).text " " "\n" ["a", "b", "!", "-"] == "a-b!"
#guard (TextLayout.mk none (some 1) [] [] none none).text " " "\n" ["a", ""] == "a"
#guard (TextLayout.mk (some 0) none [] [] none none).text " " "\n" ["-"] == "\n"
#guard (TextLayout.mk none none [] [] none none).text " " "\n" ["a", "b"] == "a b\n"
#guard (TextLayout.mk none none [] [] none none).text "" "" [] == ""
-- What the text goes to, and whether that is flushed, is no text of its own.
#guard (TextLayout.mk none none [] [] (some 1) none).text " " "\n" ["a", "", "b"] == "a b\n"
#guard (TextLayout.mk none none [] [] (some 1) (some 2)).text " " "\n" ["a", "", "", "b"] == "a b\n"
-- A joined argument goes on the text of the one before it.
#guard (TextLayout.mk none none [1] [] none none).text " " "\n" ["a", "b", "c"] == "ab c\n"

-- The layout is read back from the first argument, and only a layout is one.
#guard [TextLayout.mk none none [] [] none none, ⟨some 0, none, [], [], none, none⟩, ⟨some 12, some 3, [2, 3], [], none, none⟩,
    ⟨none, some 4, [], [1, 2], none, none⟩, ⟨none, some 0, [], [], some 2, none⟩, ⟨some 3, none, [], [], some 2, some 1⟩].all fun l =>
  splitLayout [l.mark, .int 1] == (some l, [.int 1])
#guard splitLayout [.int 1] == (none, [.int 1])
#guard splitLayout [.funRef "f"] == (none, [.funRef "f"])
#guard splitLayout [] == (none, [])

end MojoGrimoireTest.Core.TextLayout
