import MojoGrimoireTest.Parse.RangeProgram

/-!
How the type of a subscript is resolved before using the result,
including as the origin of a reference (#239).
-/

namespace MojoGrimoireTest.Parse.RangeGetterOrigins

open MojoGrimoire.Core MojoGrimoire.Interp
open MojoGrimoireTest.Parse.RangeProgram

-- A subscript is still a subscript when it looks like a collection type.
-- Resolve it before the next projection, conversion, call or assignment.
private def shadow (name receiver : String) := ["var " ++ name ++ " = " ++ receiver, "var i = 0"]

#guard ["range(5)", "5"].all fun receiver =>
  let vars := shadow "List" receiver
  ["List[Int] = 3", "List[Int] += 3", "print(List[Int][0])",
   "List[Int][0] = 3", "var x: Int = List[Int](missing)"].all fun use =>
    rejects (vars ++ [use]) "typeMismatch"

#guard ["range(5)", "5"].all fun receiver =>
  let vars := shadow "List" receiver
  ["List[missing] = 3", "List[missing] += 3", "print(List[missing][0])",
   "List[missing][0] = 3", "var x: Int = List[i](missing)"].all fun use =>
    rejects (vars ++ [use]) "unknownVariable"

#guard ["range(5)", "5"].all fun receiver =>
  let vars := shadow "Array" receiver
  ["print(len(Array[Int, 1]))", "print(len(Array[i, 1](1)))",
   "var x: Int = Array[Int, 1](missing)"].all fun use =>
    rejects (vars ++ [use]) "arityMismatch"

#guard rejects (shadow "Array" "range(5)" ++ ["print(len(Array[missing, 1](1)))"]) "unknownVariable"

-- A malformed subscript on a hidden collection name precedes the
-- failure to bind the result of a call. Its receiver may be a
-- collection itself. An unshadowed List constructor is different.
#guard ["var List = [1]", "var List: List[Int] = [1]"].all fun decl =>
  rejects [decl, "ref x = List[missing]()"] "unknownVariable" &&
  rejects [decl, "ref x = List[Int]()"] "noMatchingMethod"

-- The unknown index is the bound call's own error, before the binding
-- (#1595; probe error-order/ref_list_unknown_param).
#guard rejects ["ref x = List[missing]()"] "unknownVariable"

-- A failed getter produces no integer that could exclude the loop.
-- Check the same source as written and after binding its result.
private def loopError (source kind : String) : Bool :=
  let vars := ["var List = range(5)", "var Array = range(5)", "var x = 0"]
  rejects (vars ++ ["for i in " ++ source ++ ":", "    pass"]) kind &&
  rejects (vars ++ ["var t = " ++ source, "for i in t:", "    pass"]) kind

#guard loopError "List[missing]" "unknownVariable"
#guard loopError "List[Int]" "typeMismatch"
#guard loopError "List[Int]()" "typeMismatch"
#guard loopError "Array[missing, 1]" "unknownVariable"
#guard loopError "Array[Int, 1]" "arityMismatch"
#guard loopError "Array[x, 1]" "arityMismatch"
#guard loopError "Array[Int, 1]()" "arityMismatch"
#guard rejects ["var List = range(5)", "var x = 0", "for i in List[x]:", "    pass"] "missingMethod"
#guard prints ["var List = range(2)", "for i in List:", "    print(i)"] ["0", "1"]

#guard roundTrip ["var List = range(5)", "var Array = 4", "var i = 1", "List[Int] = 4",
  "print(List[missing][0], Array[List[i], 1], List[Int](missing))"]

-- Only the inner getter has a single argument. It matches a Bool here.
private def structGetter := ["@fieldwise_init", "struct S(Movable):", "    var x: Int",
  "    def __getitem__(self, i: Bool) -> Int:", "        return self.x"]
private def nested (i : String) := ["var List = S(1)", "var Array = range(5)", "var i = " ++ i]

#guard prints (nested "True" ++ ["print(List[i])"]) ["1"] structGetter
#guard rejects (nested "True" ++ ["Array[List[i], 1]"]) "arityMismatch" structGetter
#guard rejects (nested "1" ++ ["Array[List[i], 1]()"]) "typeMismatch" structGetter

-- Saving a location in an augmented assignment must preserve the
-- receiving getter's choice of index type.
private def same := ["def same(ref x: Int) -> ref[x] Int:", "    return x"]
private def target := ["var n = 0", "var r = range(5)"]

#guard ["r[[same(n)[0]]] += 1", "r[[1]][same(n)[0]] += 1", "r[[]][same(n)[0]] += 1",
  "r[[1, 2]][same(n)[0]] += 1"].all fun use =>
    rejects (target ++ [use]) "typeMismatch" same

-- The first index still comes first when the other mentions a call.
#guard ["r[missing][same(n)[True]] += 1", "r[same(missing)[0]][True] += 1",
  "r[0][same(missing)[0]] += 1", "r[0][same(n)[0]] += missing"].all fun use =>
    rejects (target ++ [use]) "unknownVariable" same

#guard ["r[[1]][same(missing)[0]] += 1", "r[True][same(missing)[0]] += 1",
  "r[same(n)[True]][missing] += 1", "r[0][same(n)[True]] += 1"].all fun use =>
    rejects (target ++ [use]) "typeMismatch" same

#guard prints ["var n = 0", "var xs = [1]", "xs[[same(n)[0]]] += 1", "print(xs)"] ["[2]"] same
#guard prints ["var n = 0", "var xs = 1", "xs[[0]][same(n)[0]] += 1", "print(xs)"] ["2"] same

-- A core program can supply a place directly instead of the named
-- getter. Its result has no mutable location in the range either.
private def getter : Expr := .place (.index (.var "r") (.int 0))
private def withSame (tail : List Stmt) : Program :=
  let sameInt : FunDecl := ⟨"same", [⟨.ref, "x", .int⟩], .int, [.ret (some (.place (.var "x")))],
    some ["x"], false⟩
  let body := Stmt.decl "r" (RangeType.mk .zero .int).ty (some (.call "range" [.int 5])) :: tail
  { structs := [], funs := [sameInt, ⟨"main", [], .noneType, body, none, false⟩] }

private def forwarded (arg : Expr) (tail : List Stmt) : Program :=
  withSame (.refDecl "y" (.call "same" [arg]) :: tail)

-- A fresh argument is distinct from a reference already bound to a
-- temporary, which is subject to the expression statement rule (#379).
#guard [getter, .method (.var "r") "__getitem__" [.int 0],
    .place (.index (.index (.var "r") (.int 0)) (.int 0))].all fun arg =>
  let call := Expr.call "same" [arg]
  run (withSame [.expr call, .discard call]) 1000 == .finished []

#guard ["r[0]", "r.__getitem__(0)", "r[0][0]"].all fun arg =>
  let call := "same(" ++ arg ++ ")"
  prints ["var r = range(5)", call, "_ = " ++ call] [] same

-- Preserve the existing restriction on an already-bound reference
-- (#379). The compiler accepts this form. See the gap in #1525.
#guard run (forwarded getter [.expr (.call "same" [.place (.var "y")])]) 1000 ==
  .rejected ⟨"main", .notAPlace "same"⟩

#guard run (forwarded getter [.print [.place (.var "y")]]) 1000 == .finished ["0"]
#guard run (forwarded getter [.assign (.var "y") (.int 7)]) 1000 ==
  .rejected ⟨"main", .immutablePlace (.var "y")⟩
#guard run (forwarded (.place (.field (.var "r") "curr"))
  [.assign (.var "y") (.int 7), .print [.place (.field (.var "r") "curr")]]) 1000 == .finished ["7"]

-- A direct range element cannot advance as a mutable iterator. Its
-- integer lane is checked against the parameter before write-back.
private def advance (arg : Place) : Program :=
  let body := [Stmt.decl "r" (RangeType.mk .zero .int).ty (some (.call "range" [.int 5])),
    .print [.call "next" [.place arg]]]
  { structs := [], funs := [⟨"main", [], .noneType, body, none, true⟩] }

#guard run (advance (.index (.var "r") (.int 0))) 1000 matches
  .rejected ⟨"main", .immutablePlace _⟩
#guard run (advance (.index (.index (.var "r") (.int 0)) (.int 0))) 1000 matches
  .rejected ⟨"main", .typeMismatch ..⟩

-- Initializing each field individually does not construct a whole
-- range. Neither spelling can use it in place of a constructed value.
private def boolGetter (element : Expr) : Program :=
  let body := [Stmt.decl "r" (RangeType.mk .zero .bool).ty none,
    .assign (.field (.var "r") "curr") (.bool false),
    .assign (.field (.var "r") "end") (.bool true),
    .ifElse element [.print [.int 1]] [.print [.int 0]]]
  { structs := [], funs := [⟨"main", [], .noneType, body, none, false⟩] }

#guard [getter, .method (.var "r") "__getitem__" [.int 0]].all fun e =>
  run (boolGetter e) 1000 matches .rejected ⟨"main", .uninitializedUse _⟩

end MojoGrimoireTest.Parse.RangeGetterOrigins
