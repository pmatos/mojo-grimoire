import MojoGrimoire.Core.Graphemes
import MojoGrimoire.Core.TextSearch

/-!
The clusters of a text and searches in it (#1820). The expected values are
the pinned compiler's (`tests/sweep/characters/README.md` and
`tests/sweep/string-methods/README.md`).
-/

namespace MojoGrimoireTest.Core.Graphemes

open MojoGrimoire.Core

private def count (s : String) : Nat := (graphemes s).length

#guard count "" == 0 && count "abc" == 3 && count "a\r\nb" == 3 && count "\n\r" == 2
#guard count "e\u0301x" == 2 && count "\u0301" == 1 && count "\n\u0301" == 2
-- Flags form pairs.
#guard count "🇩🇪🇫🇷" == 2 && count "🇩🇪🇫" == 2
-- Pictures around a joiner, and a joiner after a letter.
#guard count "👩\u200d👧" == 1 && count "a\u200d👧" == 2
-- Hangul syllables, whole and in parts.
#guard count "한국" == 2 && count "\u1112\u1161\u11ab" == 1

-- The clusters are the text again.
#guard ["a\r\nb", "🇩🇪🇫", "e\u0301x"].all fun s => String.join (graphemes s) == s

#guard textFind "hello" "l" 0 false == some 2 && textFind "hello" "l" 0 true == some 3
#guard textFind "hello" "" 0 true == some 5 && textFind "hello" "" 6 false == none
#guard textFind "hello" "h" (-99) false == some 0 && textFind "hello" "o" (-1) false == some 4
#guard textFind "aéb" "b" 0 false == some 3

#guard codepoint? 0xD800 == none && codepoint? (-1) == none && codepoint? 0x110000 == none
#guard codepoint? 233 == some 'é'

end MojoGrimoireTest.Core.Graphemes
