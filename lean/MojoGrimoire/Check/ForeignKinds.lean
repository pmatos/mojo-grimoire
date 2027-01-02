import MojoGrimoire.Check.LibraryForeign
import MojoGrimoire.Core.ForeignLayout
import MojoGrimoire.Core.SystemCall

/-!
What a program and a C function pass each other (#1907).

No declaration says what a C function takes, so each call of it does, with the
types of its arguments and of its result. All calls of one C function that the
program can reach agree on the kinds of these (`ForeignKind`), or of those that
they call fixed (`num_fixed_args`, #2086), those in the library included
(`MojoGrimoire.Check.LibraryForeign`). None of them is of a function that the
program exports (`exports`). A program that breaks this is rejected after every
other error is looked for (`tests/sweep/c-calls/README.md`).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- What the instantiation of a call of the C function `f` finds, which passes
values of the types `ps` and takes one of the type `r`: a `String` among them,
which C cannot take, or their kinds. If the call says how many of them are
fixed, `fixed`, the kinds of the others are free. It is nothing for a type whose
kinds the model does not have, which `MojoGrimoire.Parse.foreignOutside`
names, for a call of the system, which is no function, and for the function at an address, which
nothing names before the program runs (#2506). -/
def foreignEvent (prog : Program) (f : Name) (fixed : Option Nat) (ps : FnParams) (r : Ty) :
    Option InstEvent :=
  if (callRegisters? f).isSome || f == addressedFunction then none else
  let ts := ps.toList.map (·.2.2)
  if ts.any (· matches .string | .str _) then some (.fail (.violatedConstraint .string externalCall)) else do
  let result ← foreignKinds prog r
  let args ← argumentKinds prog result ts
  let args := match fixed with
    | some n => (args.take n).flatten ++ [.rest]
    | none => args.flatten
  return .foreign f args result

/-- Records the calls of C functions in the library's `print`. -/
def recordPrint : CheckM Unit := do
  writingCalls.forM instRecord

/-- Rejects the bodies `reached` of the program, given what the check of each
of `bodies` records, when two calls in them of one C function do not agree on
the kinds of what they pass and take, or when a function that the program
exports, one of `exported`, has the symbol of a C function that they call. What
writes to a descriptor calls C's `write` if `writes` says that it writes a text. -/
def checkForeign (bodies : List (Name × Thunk (Except CheckError (List InstEvent)))) (writes : Name → Bool) (reached : List Name)
    (exported : List (Name × String)) : Except Rejection Unit := do
  let mut known : List (Name × List ForeignKind × List ForeignKind) := []
  for (w, check) in bodies do
    if reached.contains w then
      if let .ok events := check.get then
        for e in events do
          let e := match e with
            | .sends writer => if writes writer then sendingCall else e
            | e => e
          if let .foreign f args result := e then
            if exported.any (·.2 == f) then throw ⟨w, .conflictingSignature f⟩
            match known.lookup f with
            | none => known := (f, args, result) :: known
            | some kinds => if kinds != (args, result) then throw ⟨w, .conflictingSignature f⟩

end MojoGrimoire.Check
