import MojoGrimoireGen.Reject
import MojoGrimoireGen.Closures
import MojoGrimoire.Comptime.Program
import MojoGrimoire.Comptime.Expand
import MojoGrimoire.Core.Foreign

/-!
The list of the mutations of `MojoGrimoireGen.Reject`, with those that add
code which the pass of compile-time code reads: `unprovenConstraint`,
`notMaterializable`, `failedEvaluation`, `transferFromConstant` and
`invalidParameter` by a declaration with parameters or a constant (#1814),
`invalidCapture` and `notCaptured` by a closure (#937), and `conflictingSignature` by two calls of one C function that pass numbers
of 64 and of 32 bits (#1907).
-/

namespace MojoGrimoireGen.Reject

open MojoGrimoire MojoGrimoire.Core

/-- `prog` with the function `fd`, whose parameters in brackets and claims
are `sig`, added before `main`. -/
def addOpen (prog : Program) (fd : FunDecl) (sig : CtSig) : Program :=
  let p := addFun prog fd
  { p with signatures := p.signatures ++ [(fd.name, sig)] }

/-- `prog` with the constant `mc` of the value `e` before all else. -/
def addConstant (prog : Program) (e : Expr) : Program :=
  { prog with constants := { owner := none, name := "mc", sig := {}, ty := .unknown, value := some e, before := 0 } :: prog.constants }

/-- The parameter `n: Int` in brackets, with the default value `d`. -/
def intParam (n : Name) (d : Option Expr := none) : CtParam := { name := n, bounds := ["Int"], default := d }

/-- The compile-time code that makes the program rejected with each class
that only such code has (#1814). -/
def comptimeCode : List (String × (Program → Program)) := [
  ("unprovenConstraint", fun p =>
    let call (f : Name) (n : Expr) : Stmt := .expr (.callValue .unknown (.place (.index (.var f) n)) [])
    let claims := [.binary .gt (.place (.var "n")) (.int 0)]
    let p := addOpen p ⟨"mf", [], .noneType, [.pass], none, false⟩ { params := [intParam "n"], claims }
    let p := addFun p ⟨"mg", [], .noneType, [call "mf" (.place (.var "n"))], none, false⟩
    let p := { p with generics := p.generics ++ [("mg", [("n", ["Int"])])] }
    atEnd p [call "mg" (.int 1)]),
  ("notMaterializable", fun p =>
    atEnd (addConstant p (.list .unknown [.int 1, .int 2])) [.decl "m0" .unknown (some (.place (.var "mc")))]),
  ("failedEvaluation", fun p =>
    let body : List Stmt := [.decl "m0" (.list .int) (some (.list .unknown [.int 1])),
      .ret (some (.place (.index (.var "m0") (.place (.var "h")))))]
    let p := addFun p ⟨"mf", [⟨.read, "h", .int⟩], .int, body, none, false⟩
    atEnd (addConstant p (.call "mf" [.int 5])) [.print [.place (.var "mc")]]),
  ("transferFromConstant", fun p =>
    atEnd (addConstant p (.int 3)) [.decl "m0" .unknown (some (.transfer (.var "mc")))]),
  ("invalidParameter", fun p => addOpen p ⟨"mf", [], .noneType, [.pass], none, false⟩
    { params := [intParam "n" (some (.int 1)), intParam "m"] })]

/-- The calls of C functions that make the program rejected with each class
that only such calls have (#1907). They start `main`, since they count only where they
can run, and what `main` does may always end it early. -/
def foreignCode : List (String × (Program → Program)) := [
  ("conflictingSignature", fun p =>
    let call (n : Expr) : Stmt := .print [.call "external_call[\"labs\", Int]" [n]]
    let p := { p with constants := (foreignImport? externalCall).toList ++ p.constants }
    { p with funs := p.funs.map fun fd =>
        if fd.name == "main" then { fd with body := [call (.int 1), call (.call "Int32" [.int 1])] ++ fd.body } else fd })]

/-- Every mutation, with the class of the rejection it makes. -/
def mutations : List (String × (Program → Program)) :=
  inMain ++ calls ++ bodies ++ generics ++ structs ++ comptimeCode ++ decorated ++ unpacked ++ foreignCode ++ mishandled ++ [
  ("invalidCapture", fun p => atEnd p (captureOf [movedImm])),
  ("notCaptured", fun p => atEnd p (captureOf []))]

/-- The rejection of the program `prog` as parsed, whose compile-time code, if
it has any, is read first. -/
def rejection? (prog : Program) : Option Check.Rejection :=
  let checked (p : Program) : Option Check.Rejection := match Check.checkProgram (Parse.inferRaw p) with
    | .ok _ => none
    | .error r => some r
  if !Comptime.usesComptime prog && !nests prog then checked prog else
  match Comptime.expand (fun _ => none) prog with
  | .ok p => checked p
  | .error (.rejected r) => some r
  | .error (.outside _) => none

end MojoGrimoireGen.Reject
