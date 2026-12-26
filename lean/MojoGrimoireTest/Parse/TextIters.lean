import MojoGrimoireTest.Parse.RangeProgram

/-!
Iterators over a text as values, lists of views, and texts made from bytes
(#1820). `tests/sweep/{text-iterators,text-bytes}/` have what the reference
compiler does with programs like these.
-/

namespace MojoGrimoireTest.Parse.TextIters

open MojoGrimoireTest.Parse.RangeProgram

/-- The text that the programs below cut. -/
private def text : String := "var s: String = \"aéb\""

-- Each use of an iterator but `next` leaves it where it is.
#guard prints [text, "var it = s.codepoints()", "_ = it.next()", "print(List(it), len(it))"] ["[é, b] 2"]
#guard rejects [text, "var it = s.codepoints()", "s += \"x\"", "print(len(it))"] "invalidatedReference"
#guard rejects [text, "print(Bool(s.codepoints()))"] "noMatchingInit"
#guard prints [text, "print(s.codepoints().count(), s.bytes().bounds())"] ["3 (4, 4)"]
#guard prints [text, "var it = s.codepoint_slices()", "var o = it.next()", "print(o.value(), it.peek_next().value(), it.next_back().value())"]
  ["a é b"]
#guard rejects [text, "print(s.codepoints().next().value())"] "immutablePlace"
#guard rejects [text, "var it = s.graphemes()", "var o = it.next()", "s += \"x\"", "print(o.value())"] "invalidatedReference"

-- One that goes backwards does so in its rounds, not for `next()`.
#guard prints [text, "var it = s.graphemes_reversed()", "print(it.nth(0).value(), it.next().value(), List(it))"] ["b a [b, é]"]

-- `zip` owns an iterator that a variable holds when that is cheaper, but cannot copy this one.
#guard rejects ["var xs: List[Int] = [1]", "var e = enumerate(xs)", "var z = zip(e, [1], [2])"] "ambiguousCall"
#guard rejects ["var xs: List[Int] = [1]", "var e = enumerate(xs)", "var z = zip(e, [1], [2], [3])"] "implicitCopy"

-- Each grapheme cluster comes with the number of its first byte.
#guard prints [text, "for i, g in s.grapheme_indices():", "    print(i, g)"] ["0 a", "1 é", "3 b"]
#guard rejects [text, "print(len(s.grapheme_indices()))"] "noMatchingInit"

-- An iterator that a variable holds stays where it is when a loop walks it.
#guard prints [text, "var it = s.codepoint_slices()", "for c in it:", "    print(c)", "print(len(it))"] ["a", "é", "b", "3"]
#guard prints [text, "var e = enumerate(s.graphemes())", "_ = next(e)", "print(next(e)[1])"] ["é"] (raises := true)
#guard rejects [text, "var it = s.graphemes()", "for c in it:", "    c = s[byte=0:1]"] "immutablePlace"

-- A list of views shows the text that they are taken from.
#guard prints [text, "print([c for c in s.codepoint_slices()])"] ["[a, é, b]"]
#guard rejects [text, "var l = [c for c in s.codepoint_slices()]", "s += \"x\"", "print(l)"] "invalidatedReference"
#guard prints [text, "for i, c in enumerate(s.codepoint_slices()):", "    print(i, c)"] ["0 a", "1 é", "2 b"]
#guard rejects [text, "var l = [s.strip()]", "s += \"x\"", "print(l)"] "invalidatedReference"

-- A text of bytes shows them where they are.
#guard prints ["print(StringSpan(unsafe_from_utf8=\"abc\".as_bytes()[1:]))"] ["bc"]
#guard rejects ["var l: List[UInt8] = [104, 105]", "var t = StringSpan(unsafe_from_utf8=l)", "l.append(106)", "print(t)"]
  "invalidatedReference"
#guard outside ["var l: List[UInt8] = [104, 105]", "var t = StringSpan(unsafe_from_utf8=l)", "l[0] = 65", "print(t)"] 2

-- A pointer to the bytes of a view reads what the view shows.
#guard prints ["var s: String = \"abc\"", "var p = s[byte=1:].unsafe_ptr()", "print(p[], (p + 1)[])"] ["98 99"]
#guard rejects ["var s: String = \"abc\"", "var p = s[byte=1:].unsafe_ptr()", "s += \"d\"", "print(p[])"]
  "invalidatedReference"

end MojoGrimoireTest.Parse.TextIters
