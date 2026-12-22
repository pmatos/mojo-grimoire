import MojoGrimoire.Check.Instantiate

/-!
Tests of the search for cycles of fields that the compiler rejects: how far
it runs, and which struct it reports.
-/

namespace MojoGrimoireTest.Check.Cycles

open MojoGrimoire.Core MojoGrimoire.Check

/-- `@fieldwise_init struct S: var f₁: t₁; …`, a struct of the fields `fs`. -/
private def fw (n : Name) (fs : List (Name × Ty)) : StructDecl := ⟨n, fs, .none, true, none, none, [], [], false, [], false, [], false, [], []⟩

/-- A program of the structs `ss` and an empty `main`. -/
private def structsProgram (ss : List StructDecl) : Program :=
  { structs := ss, funs := [⟨"main", [], .noneType, [], none, false⟩] }

/-- The verdict on a program with the structs `ss` and an empty `main`. -/
private def cyc (ss : List StructDecl) : Option CheckError :=
  match checkProgram (structsProgram ss) with
  | .ok () => none
  | .error r => some r.error

/-- The structs `S0`, …, `S(n-1)`, each holding the next in a field of type
`wrap (S(i+1))`, the last holding `last`. -/
private def chain (n : Nat) (wrap : Ty → Ty) (last : Ty) : List StructDecl :=
  (List.range n).map fun i =>
    fw s!"S{i}" [("next", if i + 1 == n then last else wrap (.struct s!"S{i + 1}"))]

-- The search runs to the end of the longest chain: a ring of plain edges
-- through eight structs is rejected, a ring of lists accepted, and so is a
-- chain of plain edges through all of them that ends in an `Int`. A chain
-- that ends in a struct the program lacks names no declaration (#237).
#guard cyc (chain 8 id (.struct "S0")) == some (.recursiveStruct "S0")
#guard cyc (chain 8 .list (.list (.struct "S0"))) == none
#guard cyc (chain 8 id .int) == none
#guard cyc (chain 8 id (.struct "U")) == some (.unknownVariable "U")

-- A search that runs out of fuel before it has searched every struct gives
-- the struct it is at, which rejects the field, rather than accepting it.
-- With fuel enough, a chain that ends in an `Int` enters no struct twice,
-- and a ring is entered again where it started.
#guard (reentered (structsProgram (chain 4 id .int)) (!throughList ·) 2 [] [] "S0").1 == some "S2"
#guard (reentered (structsProgram (chain 4 id .int)) (!throughList ·) 5 [] [] "S0").1 == none
#guard (reentered (structsProgram (chain 4 id (.struct "S0"))) (!throughList ·) 5 [] [] "S0").1 == some "S0"

/-- The structs `S0`, …, `S(n-1)`, each holding the next twice, by value,
the last holding an `Int`: a lattice with `2^n` paths and no cycle. -/
private def lattice (n : Nat) : List StructDecl :=
  (List.range n).map fun i =>
    fw s!"S{i}" (if i + 1 == n then [("i", .int)]
      else [("a", .struct s!"S{i + 1}"), ("b", .struct s!"S{i + 1}")])

-- A struct searched to the end is not searched again, so a lattice of
-- forty levels, with 2^40 paths, is searched at once and accepted (#1401).
#guard cyc (lattice 40) == none

-- A struct that only reaches a ring reports the ring's first struct it
-- enters again, not itself (#1394).
#guard cycleThrough (structsProgram (chain 4 id (.struct "S1"))) "R" (.array (.struct "S0") 2) ==
  some "S1"

end MojoGrimoireTest.Check.Cycles
