import MojoGrimoire.Core.Quick.Lookup
import MojoGrimoire.Parse.InferRounds
import Std.Data.HashSet

/-!
The declarations that only inference finds a long program to need.

Inference of a long program takes most of the time that it takes to read the
program, and `inferRounds` repeats it for each declaration that leads to
another. Here the rounds between the first and the last look only at the
bodies that use something new. The last still infers the whole program, so it
finds what these missed.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The program `prog` with the declarations that `inferred`, which inference
makes of it or of a part of it, needs: one round of `inferRounds`. -/
def withNeeded (prog inferred : Program) : Program :=
  (inferRounds (fun _ => inferred) prog 1).1

/-- Whether `next`, which has the declarations of `prog` first, has no other. -/
def sameDeclarations (prog next : Program) : Bool :=
  next.structs.length == prog.structs.length && next.funs.length == prog.funs.length

/-- The program `next`, which has the declarations of `prog` first, with no
more bodies than the new ones and those that use a new declaration, as
`inferred` has them after inference. -/
def usingNew (prog next inferred : Program) : Program :=
  let new : Std.HashSet Name := .ofList <|
    (next.structs.drop prog.structs.length).map (·.name) ++ (next.funs.drop prog.funs.length).map (·.name)
  let uses (body : List Stmt) : Bool := (Stmt.blockCallNames body).any fun f =>
    let f := calleeName f
    new.contains f || (calleeMethod f).any (new.contains ·.1) || (vectorStructs f).any new.contains
  let cut (fd : FunDecl) (inferred : Option FunDecl) : FunDecl :=
    if inferred.any (!uses ·.body) then { fd with body := [.pass] } else fd
  let each (fds inferred : List FunDecl) : List FunDecl :=
    let inferred := inferred.toArray
    fds.zipIdx.map fun (fd, i) => cut fd inferred[i]?
  let structs := inferred.structs.toArray
  { next with
    funs := each (next.funs.take prog.funs.length) inferred.funs ++ next.funs.drop prog.funs.length
    structs := next.structs.zipIdx.map fun (sd, i) => match structs[i]? with
      | none => sd
      | some q => { sd with
          init := sd.init.map (cut · q.init), methods := each sd.methods q.methods
          deinit := sd.deinit.map fun body => if q.deinit.any (!uses ·) then [.pass] else body } }

/-- The program `next`, which `withNeeded` makes of `prog` and `inferred`,
with the declarations that the bodies need which use a new one, and so on, up
to `fuel` times. -/
def withAllNeeded (infer : Program → Program) (prog next inferred : Program) : Nat → Program
  | 0 => next
  | fuel + 1 =>
    if sameDeclarations prog next then next else
    let inferred := infer (usingNew prog next inferred)
    withAllNeeded infer next (withNeeded next inferred) inferred fuel

/-- What `inferRounds` gives, found in fewer rounds of the whole program when
it is long: the bodies that use none of what is new wait for the last round
(`withAllNeeded`). -/
def neededRounds (infer : Program → Program) (prog : Program) : Nat → Program × Program
  | 0 => inferRounds infer prog 0
  | fuel + 1 =>
    if !prog.isLong then inferRounds infer prog (fuel + 1) else
    let q := infer prog
    let next := withNeeded prog q
    if sameDeclarations prog next then (prog, joinLoopElses q)
    else neededRounds infer (withAllNeeded infer prog next q fuel) fuel

end MojoGrimoire.Parse
