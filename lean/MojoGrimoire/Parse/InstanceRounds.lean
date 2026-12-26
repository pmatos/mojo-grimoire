import MojoGrimoire.Parse.Generics

/-!
The rounds in which inference finds the instances of generic functions that a
program needs (#1333).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The program `prog` with the instances `insts` declared after its other
declarations: an instance of a generic method `S.m`, named `S.m[…]`, as
a method of the struct `S`, after its other members. -/
def withInstances (prog : Program) (insts : List FunDecl) : Program :=
  let (methods, funs) := insts.partition fun fd =>
    (decodeInstance fd.name).any (·.1.contains '.')
  Program.adding prog (methods.map fun fd => ((fd.name.splitOn ".").headD "", fd)) funs

/-- Infers the program `base`, whose archetypes stand in its generic
functions (`withArchetypes`), with `infer`, with the instances `insts`
and then each other instance that an inferred body calls
(`instanceOf`), declared after the program's declarations, until the
bodies call no other or `fuel` rounds have passed. What `infer` makes of a generic
declaration can change its instances (`marked`). -/
def inferInstances (infer : Program → Program) (marked : Program → FunDecl → FunDecl) (base : Program) :
    Nat → List FunDecl → Program
  | 0, insts => infer (withInstances base insts)
  | n + 1, insts =>
    let q := infer (withInstances base insts)
    let called := (programCallNames q).eraseDups.filter fun f => !insts.any (·.name == f)
    match called.filterMap (instanceOf base) with
    | [] => q
    | more => inferInstances infer marked base n (insts ++ more.map (marked q))

/-- The rounds of instances that inference makes at most
(`inferInstances`): an instance that calls a generic function at a type
deeper than its own makes another at each round. -/
def instanceRounds : Nat := 16

end MojoGrimoire.Parse
