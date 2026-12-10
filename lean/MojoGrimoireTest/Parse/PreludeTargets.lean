import MojoGrimoire.Parse.Subset
import MojoGrimoire.Interp.Run

/-!
Tests of an assignment without `var` to a name of the standard library's
prelude (#411). With no variable or parameter of that name in scope, the
compiler finds the library's declaration, which may not change:
`immutablePlace`, before the value is typed, for `=` and each augmented
assignment. A variable or a parameter of that name is assigned as any
other. A name of no declaration keeps its earlier verdict. A function of
the program of that name, assigned to, is a function used as a value,
outside the subset (#409). Each verdict is the pinned compiler's for the
program, probed on the nightly 1.3.0.dev2026111905, but where a comment
says otherwise.
-/

namespace MojoGrimoireTest.Parse.PreludeTargets

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- Parses and runs the program whose lines are `ls`, as the driver does; a
syntax error, or a construct outside the subset, gives `none`. -/
private def runLines (ls : List String) : Option Outcome :=
  match parseSubset ("\n".intercalate ls) with
  | .ok prog => some (run prog 100000)
  | .error _ => none

private def mainOf (body : List String) : List String :=
  ["def main():"] ++ body.map ("    " ++ ·)

private def rejectsIn (ls : List String) (e : CheckError) (fn : String := "main") : Bool :=
  runLines ls == some (.rejected ⟨fn, e⟩)

private def rejects (body : List String) (e : CheckError) : Bool :=
  rejectsIn (mainOf body) e

private def prints (ls out : List String) : Bool :=
  runLines ls == some (.finished out)

-- Each name, assigned and augmented.
#guard preludeNames.all fun x =>
  rejects [s!"{x} = 5", "print(1)"] (.immutablePlace (.var x)) &&
  rejects [s!"{x} += 5", "print(1)"] (.immutablePlace (.var x))
-- The newly probed names have their own list, rather than relying only on
-- `preludeNames`, so removing one from the model cannot weaken this guard.
#guard ["Dict", "Optional", "Float64", "UInt", "Tuple", "Span", "Error", "Some",
    "Equatable", "Hashable", "ord", "chr", "hash", "swap", "repr", "reversed",
    "enumerate", "zip", "input"].all fun x =>
  rejects [s!"{x} = 5", "print(1)"] (.immutablePlace (.var x))
-- The traits of the prelude that #875 adds, by their own list too, for
-- `=` and `+=`; and every trait of the prelude is a prelude name.
#guard ["Absable", "AnyType", "Boolable", "Comparable", "Defaultable", "Deinitable",
    "EnumLike", "Floatable", "FloatableRaising", "Identifiable", "Indexer", "Intable",
    "IntableRaising", "Iterable", "IterableOwned", "Iterator", "KeyElement",
    "RegisterPassable", "ReversibleRange", "Roundable", "Sized", "SizedRaising",
    "Writer"].all fun x =>
  rejects [s!"{x} = 1", "print(1)"] (.immutablePlace (.var x)) &&
  rejects [s!"{x} += 1", "print(1)"] (.immutablePlace (.var x))
#guard preludeTraits.all preludeNames.contains
#guard preludeTraits.length == 30
-- A variable, a parameter or a field named after a trait is assigned as
-- any other, and a function of that name is called as any other.
#guard prints (mainOf ["var Sized = 1", "Sized = 2", "print(Sized)"]) ["2"]
#guard prints (mainOf ["if True:", "    var Iterator = 1", "    Iterator = 2",
    "    print(Iterator)"]) ["2"]
#guard prints (["def f(var Sized: Int) -> Int:", "    Sized = 4", "    return Sized"] ++
  mainOf ["print(f(3))"]) ["4"]
#guard prints (["def Sized() -> Int:", "    return 3"] ++ mainOf ["print(Sized())"]) ["3"]
#guard prints (["@fieldwise_init", "struct S(Movable):", "    var Sized: Int"] ++
  mainOf ["var s = S(1)", "s.Sized = 2", "print(s.Sized)"]) ["2"]
#guard rejects ["if True:", "    var Sized = 1", "    print(Sized)", "Sized = 2"]
  (.immutablePlace (.var "Sized"))
#guard rejects ["Sized = zz"] (.immutablePlace (.var "Sized"))
#guard rejects ["print(zz)", "Sized = 5"] (.unknownVariable "zz")
-- A subscript of a trait is a subscript of a prelude name, as for
-- `Copyable[0] = 1`; the compiler's "types are not subscriptable" has no
-- class.
#guard rejects ["Sized[0] = 1"] (.immutablePlace (.index (.var "Sized") (.int 0)))
#guard rejects ["len -= 1"] (.immutablePlace (.var "len"))
#guard rejects ["min *= 2"] (.immutablePlace (.var "min"))
-- Before the value's own errors, after an earlier statement's.
#guard rejects ["len = zz"] (.immutablePlace (.var "len"))
#guard rejects ["len += True"] (.immutablePlace (.var "len"))
#guard rejects ["var k: Int", "len = k"] (.immutablePlace (.var "len"))
#guard rejects ["print(zz)", "len = 5"] (.unknownVariable "zz")
#guard rejects ["len = 5", "var len = 6", "print(len)"] (.immutablePlace (.var "len"))
-- In a nested block, a function and a method.
#guard rejects ["if True:", "    len = 5", "print(1)"] (.immutablePlace (.var "len"))
#guard rejectsIn (["def f() -> Int:", "    range = 5", "    return 1"] ++
  mainOf ["print(f())"]) (.immutablePlace (.var "range")) "f"
#guard rejectsIn (["@fieldwise_init", "struct S(Movable):", "    var x: Int",
    "    def m(self) -> Int:", "        abs = 5", "        return 1"] ++
  mainOf ["var s = S(1)", "print(s.m())"]) (.immutablePlace (.var "abs")) "S.m"
-- A variable or a parameter of the name is assigned as any other.
#guard prints (mainOf ["var len = 5", "len = 6", "len += 1", "print(len)"]) ["7"]
#guard prints (["def f(var len: Int) -> Int:", "    len = 4", "    return len"] ++
  mainOf ["print(f(3))"]) ["4"]
#guard rejectsIn (["def f(len: Int) -> Int:", "    len = 4", "    return len"] ++
  mainOf ["print(f(3))"]) (.immutablePlace (.var "len")) "f"
#guard prints (mainOf ["if True:", "    var min = 1", "    min = 2", "    print(min)"]) ["2"]
-- Not a prelude name: the compiler's "implicit declaration" has no
-- class, and `String` is outside the subset (#243); both keep
-- `unknownVariable`.
#guard rejects ["y = 5"] (.unknownVariable "y")
#guard rejects ["String = 5"] (.unknownVariable "String")
#guard rejects ["InlineArray = 5"] (.unknownVariable "InlineArray")
-- A function of the program of that name, assigned to, is `immutablePlace`
-- too (#431), where #409 ruled it outside while functions as values were
-- excluded.
#guard rejectsIn (["def len() -> Int:", "    return 3"] ++ mainOf ["len = 5"])
  (.immutablePlace (.var "len"))

end MojoGrimoireTest.Parse.PreludeTargets
