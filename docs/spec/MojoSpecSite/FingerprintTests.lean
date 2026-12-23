import MojoSpecSite.Fingerprint

/-!
Tests of what a declaration's fingerprint covers. Each test elaborates a
definition twice, with the same name, and compares the two fingerprints,
leaving the environment as it was. They run when the `MojoSpecSite` library
builds, so `scripts/build-spec.sh` runs them.
-/

open Lean Elab Command

namespace MojoSpecSite.FingerprintTests

/-- The fingerprint of the declaration `n`, in the current namespace, once the command `src` is elaborated. -/
def hashAfter (src : String) (n : Name) : CommandElabM UInt64 :=
  withoutModifyingEnv <| withReader ({ · with fileMap := src.toFileMap }) do
    let n := (← getCurrNamespace) ++ n
    let stx ← match Parser.runParserCategory (← getEnv) `command src with
      | .ok stx => pure stx
      | .error e => throwError "cannot parse {src}: {e}"
    elabCommand stx
    let some h ← liftCoreM (declHash n) | throwError "{src} does not declare {n}"
    return h

/-- Fails unless the two versions `old` and `new` of `n` have different fingerprints. -/
def expectChange (what : String) (n : Name) (old new : String) : CommandElabM Unit := do
  if (← hashAfter old n) == (← hashAfter new n) then
    throwError "the fingerprint of {n} misses {what}"

/-- Fails unless the two versions `old` and `new` of `n` have the same fingerprint. -/
def expectSame (what : String) (n : Name) (old new : String) : CommandElabM Unit := do
  unless (← hashAfter old n) == (← hashAfter new n) do
    throwError "the fingerprint of {n} changes with {what}"

/-! The code of a definition counts, whatever Lean compiles it to. -/

#eval show CommandElabM Unit from
  expectChange "a change to its recursive body" `fpSum
    "def fpSum : List Nat → Nat | [] => 0 | x :: xs => x + fpSum xs"
    "def fpSum : List Nat → Nat | [] => 0 | x :: xs => x * fpSum xs"

#eval show CommandElabM Unit from
  expectChange "a change to its patterns" `fpPick
    "def fpPick : Nat → Nat | 0 => 1 | _ => 2"
    "def fpPick : Nat → Nat | 1 => 1 | _ => 2"

#eval show CommandElabM Unit from
  expectChange "a comment sign inside a string" `fpDash
    "def fpDash : String := \"a -- b\""
    "def fpDash : String := \"a -- c\""

#eval show CommandElabM Unit from
  expectChange "code after a string that holds an escaped quote" `fpQuote
    "def fpQuote : String := \"\\\" -- \" ++ \"b\""
    "def fpQuote : String := \"\\\" -- \" ++ \"c\""

#eval show CommandElabM Unit from
  expectChange "code after the character of a quote" `fpChar
    "def fpChar : List Char := ['\"', 'a'] -- \""
    "def fpChar : List Char := ['\"', 'b'] -- \""

/-! So does its type, with what a `variable` line adds to it. -/

#eval show CommandElabM Unit from do
  let withVariable (type : String) : CommandElabM UInt64 := withScope id do
    let .ok v := Parser.runParserCategory (← getEnv) `command s!"variable (fpArg : {type})"
      | throwError "cannot parse the variable line"
    elabCommand v
    hashAfter "def fpUse := fpArg" `fpUse
  if (← withVariable "Nat") == (← withVariable "Int") then
    throwError "the fingerprint of fpUse misses the type of a section variable"

/-! Comments, blank lines and blanks at the end of a line do not count. -/

#eval show CommandElabM Unit from
  expectSame "its comments and blank lines" `fpSum
    "def fpSum : List Nat → Nat
       | [] => 0
       | x :: xs => x + fpSum xs"
    "/-- The sum, with a nested /- comment -/ here. -/
     def fpSum : List Nat → Nat

       | [] => 0 -- nothing to add
       -- the rest
       | x :: xs => x + fpSum xs  "

/-! Nor does another definition of its mutual block. -/

#eval show CommandElabM Unit from
  expectSame "a change to the body of another definition of its mutual block" `fpEven
    "mutual
     def fpEven : Nat → Bool | 0 => true | n + 1 => fpOdd n
     def fpOdd : Nat → Bool | 0 => false | n + 1 => fpEven n
     end"
    "mutual
     def fpEven : Nat → Bool | 0 => true | n + 1 => fpOdd n
     def fpOdd : Nat → Bool | 0 => true | n + 1 => fpEven n
     end"

/-! Nor what its text leaves to a type that it uses, which counts by its name (ADR-2026-11-15-2030). -/

/-- The fingerprint of `n` once the commands `srcs` are elaborated in turn. -/
def hashAfterAll (srcs : List String) (n : Name) : CommandElabM UInt64 :=
  withoutModifyingEnv do
    for src in srcs.dropLast do
      let .ok stx := Parser.runParserCategory (← getEnv) `command src | throwError "cannot parse {src}"
      elabCommand stx
    hashAfter (srcs.getLastD "") n

#eval show CommandElabM Unit from do
  let use := "def fpIsA : FpKind → Bool | .a => true | _ => false"
  unless (← hashAfterAll ["inductive FpKind | a | b", use] `fpIsA)
      == (← hashAfterAll ["inductive FpKind | a | b | c", use] `fpIsA) do
    throwError "a constructor that a `_` arm covers changes the fingerprint of a match"

#eval show CommandElabM Unit from do
  let use := "def fpReset (s : FpState) : FpState := { s with x := 0 }"
  unless (← hashAfterAll ["structure FpState where (x y : Nat)", use] `fpReset)
      == (← hashAfterAll ["structure FpState where (x y z : Nat)", use] `fpReset) do
    throwError "a field that an update leaves alone changes its fingerprint"

/-! The type itself does change, and so does a statement, but not with its proof. -/

#eval show CommandElabM Unit from
  expectChange "a new constructor" `FpKind
    "inductive FpKind | a | b"
    "inductive FpKind | a | b | c"

#eval show CommandElabM Unit from
  expectChange "a change to its statement" `fpFact
    "theorem fpFact : 1 + 1 = 2 := rfl"
    "theorem fpFact : 1 + 2 = 3 := rfl"

#eval show CommandElabM Unit from
  expectSame "its proof" `fpFact
    "theorem fpFact : 1 + 1 = 2 := rfl"
    "theorem fpFact : 1 + 1 = 2 := by decide"

end MojoSpecSite.FingerprintTests
