import MojoGrimoireTest.Parse.RangeProgram

/-!
Writes to the fields of the two unit-step ranges (#239). Construction
clamps the end. A write afterwards can put it behind the current position.
-/

namespace MojoGrimoireTest.Parse.RangeFields

open MojoGrimoire.Core MojoGrimoire.Interp
open MojoGrimoireTest.Parse.RangeProgram

-- D-0032. The unbroken loops give both values at -O0 and -O1, but
-- give no output at -O2 and -O3. These are the two exact reproducers.
private def crossing (bounds head : String) : List String :=
  ["var r=range(" ++ bounds ++ ")", "r." ++ head ++ "=9223372036854775807",
   "r.end=-9223372036854775807"]

private def both := ["9223372036854775807", "-9223372036854775808"]

#guard prints (crossing "1" "curr" ++ ["for x in r: print(x)"]) both
#guard prints (crossing "0,1" "start" ++ ["for x in r: print(x)"]) both

-- A length counts to the first occurrence of end, including through wrap.
#guard [("7", "curr"), ("1, 7", "start")].all fun (bounds, head) =>
  let lengths := "print(len(r), r.__len__())"
  prints (crossing bounds head ++ [lengths, "print(next(r))", lengths, "print(r.__next__())", lengths])
    ["2 2", "9223372036854775807", "1 1", "-9223372036854775808", "0 0"] (raises := true)

-- A stop exactly at the signed minimum must also be written back
-- wrapped, including when there is no second element. The optimized
-- builds omit only the loop's line here (D-0032).
#guard prints ["var r = range(1)", "r.curr = 9223372036854775807",
  "r.end = -9223372036854775808", "for x in r: print(x)",
  "print(next(r), r.curr)", "print(List[Int](r))"]
  ["9223372036854775807", "9223372036854775807 -9223372036854775808", "[]"] (raises := true)

-- With the same live fields, an explicit stride of one is still
-- directional. Only the two unit-step forms run up to equality.
#guard prints ["var s = range(4, 1)", "var t = range(4, 1, 1)", "print(s.end, t.end)",
  "s.start = 9223372036854775807", "s.end = -9223372036854775807",
  "t.start = s.start", "t.end = s.end", "print(List[Int](s), List[Int](t))"]
  ["4 1", "[9223372036854775807, -9223372036854775808] []"]

-- The first three iterations of a 2^64 - 2 element walk are cheap.
-- Only constructing its entire list requires fuel for every element.
private def wide := ["var r = range(2, 7)", "r.start = 3", "r.end = 1"]

#guard prints (wide ++ ["print(next(r), next(r), r.start)", "var count = 0", "for i in r:",
  "    print(i)", "    count += 1", "    if count == 3: break", "print(r.start, r.end)"])
  ["3 4 5", "5", "6", "7", "5 1"] (raises := true)
#guard result (wide ++ ["print(List[Int](r))"]) == some (.failed .outOfFuel [])
#guard result (wide ++ ["var xs: List[Int] = [1]", "print(xs.__init__(r))"]) ==
  some (.failed .outOfFuel [])
#guard result (wide ++ ["print(len(r))"]) == some (.outside "a range length above Int.MAX" [])
#guard result (wide ++ ["print(r.__len__())"]) == some (.outside "a range length above Int.MAX" [])

-- After an explicit reference is bound, the field still belongs
-- to the original range. Taking a snapshot does not retarget it.
#guard roundTrip ["var r = range(7)", "ref p = r.curr", "p += next(r)", "r.end[0] = 4"] true
#guard prints ["var r = range(2, 7)", "ref p = r.start", "var s = iter(r)", "p += next(r)",
  "print(r.start, p, s.start)", "r = range(4, 9)", "print(p, r.end)"]
  ["5 5 2", "4 9"] (raises := true)
#guard prints ["var r = range(3)", "ref p = r.end", "p[0] += 1", "print(r.end)"] ["4"]
#guard prints ["var r = range(5)", "ref v = r.curr^", "v = 2", "print(r.curr, v)"] ["2 2"]
#guard prints ["var r = range(3)", "var s = r^", "r.curr += 1", "s.end = 1",
  "print(List[Int](r), List[Int](s))"] ["[1, 2] [0]"]
#guard rejects ["var r = range(3)", "ref p = r.end[0]"] "escapingReference"
#guard rejects ["var r = range(3)", "change(r.end)"] "immutablePlace"
  ["def change(x: Int):", "    x = 1"]
#guard rejects ["var r = range(3)", "r.curr = True"] "typeMismatch"
#guard rejects ["var r = range(3)", "r.curr = missing"] "unknownVariable"
#guard rejects ["var r = range(3)", "r.start = 1"] "unknownAttribute"
#guard prints ["var r = range(3)", "r.curr = 1", "print(r.curr)"] ["1"]
  ["@fieldwise_init", "struct range:", "    var curr: Int"]

-- A write through an array index takes it before the source expression.
-- The same order holds when adding through a reference to the field.
-- So does an augmented assignment directly to a computed index (#1134).
private def selected (body : List String) :=
  ["var rs = [range(2, 9), range(2, 9)]", "rs[0].start = 2", "rs[1].start = 4",
    "var counter = range(2)"] ++ body ++ ["print(rs[0].start, rs[1].start, counter.curr)"]

#guard ["start", "start[0]"].all fun target =>
  prints (selected ["rs[next(counter)]." ++ target ++ " = next(rs[next(counter)])"])
    ["4 5 2"] (raises := true)
#guard prints (selected ["ref p = same(rs[next(counter)].start)", "p += next(rs[next(counter)])"])
  ["6 5 2"] ["def same(ref x: Int) -> ref[x] Int:", "    return x"] true
#guard prints (selected ["rs[next(counter)].start += next(rs[next(counter)])"]) ["6 5 2"]
  (raises := true)

-- Source cannot name the private range type. A borrowed range parameter
-- in Core protects its fields just as it protects the whole value.
private def update (conv : Conv) : Program :=
  let t := (RangeType.mk .zero .int).ty
  let target := Place.field (.var "r") "curr"
  let change : FunDecl := ⟨"change", [⟨conv, "r", t⟩], .noneType, [.assign target (.int 2)], none, false⟩
  let body := [Stmt.decl "r" t (some (.call "range" [.int 3])),
    .expr (.call "change" [.place (.var "r")]), .print [.place target]]
  { structs := [], funs := [change, ⟨"main", [], .noneType, body, none, false⟩] }

#guard run (update .read) 1000 matches .rejected ⟨"change", .immutablePlace _⟩
#guard run (update .mutable) 1000 == .finished ["2"]

end MojoGrimoireTest.Parse.RangeFields
