import MojoGrimoire.Parse.MethodReferences
import MojoGrimoire.Parse.TemplateValues
import MojoGrimoire.Parse.ValueTransfer
import MojoGrimoire.Parse.LiteralForms
import MojoGrimoire.Parse.BoundCalls
import MojoGrimoire.Parse.WriterCalls
import MojoGrimoire.Parse.ExpectedMembers
import MojoGrimoire.Parse.VectorInits

/-!
What inference gives an expression for each type that may be expected of it
(`Forms`), and the call that it makes from the forms of its arguments.

A call asks for an argument more than once: with no type expected, to find what
the callee's name stands for, and for the parameter that it is passed to. What
the argument holds is inferred once for all of them, so that a chain of nested
calls is inferred in time linear in its depth (#335, #2474).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- What inference gives the expression `e`: `expecting` for a type expected of it,
`passed` as the argument of a parameter, and `len` as the argument of the
built-in `len`. What they share is inferred once. -/
structure Forms where
  e : Expr
  expecting : Ty → Expr × Option Ty
  passed : Param → Expr
  len : Thunk (Expr × Option Ty)

/-- What inference gives an expression before the type expected of it converts
it: `expecting` for such a type, and `len`, where the expression is an open
literal, as the argument of the built-in `len`. -/
structure OwnForms where
  expecting : Ty → Expr × Option Ty
  len : Option (Thunk (Expr × Option Ty)) := none

/-- The forms of an expression that no type expected of it changes: `r`,
inferred once. -/
def OwnForms.fixed (r : Thunk (Expr × Option Ty)) : OwnForms := { expecting := fun _ => r.get }

namespace Forms

/-- The expressions `fs`, expected to have the types `exps` in order, or
`unknown` past their end. -/
def list : List Forms → List Ty → List (Expr × Option Ty)
  | [], _ => []
  | f :: fs, exps => f.expecting (exps.headD .unknown) :: list fs exps.tail

/-- The arguments `fs` of a call for the parameters `prms`, with no type expected
past their end. -/
def args : List Forms → List Param → List Expr
  | f :: fs, prm :: prms => f.passed prm :: args fs prms
  | fs, [] => (list fs []).map (·.1)
  | [], _ :: _ => []

/-- `args`, with the arguments that are inferred already
(`TyEnv.reusedArgs`) taken as they are. -/
def argsWith : List Forms → List Param → List (Expr × (Param → Option Expr)) → List Expr
  | _, [], ds@(_ :: _) => ds.map (·.1)
  | f :: fs, prm :: prms, (_, reuse) :: ds => (reuse prm).getD (f.passed prm) :: argsWith fs prms ds
  | fs, prms, _ => args fs prms

end Forms

/-- Whether the type expected of a call of `f` may change more than the
conversion of its result: that of a name that stands for no function, such as
of a tuple, a conditional, braces or a member `.c`. -/
def readsExpected (f : Name) : Bool := f.startsWith "$"

/-- Whether a part of `e` takes the type that is expected of `e` itself for its
start (`TyEnv.start`): `e`, or an argument in it that is a place, starts with
`.c`. -/
def usesStart (e : Expr) : Bool :=
  startsExpected e || match e with
    | .call _ es | .method _ _ es | .callValue _ _ es | .list _ es | .listInit _ es => es.any startsExpected
    | _ => false

/-- The call of `f` with the arguments `fs`, where the type `exp` is expected,
and its type, if it has one. -/
def TyEnv.calledForms (prog : Program) (env : TyEnv) (exp : Ty) (f : Name) (fs : List Forms) : Expr × Option Ty :=
  let args := fs.map (·.e)
  let typed := Thunk.mk fun _ => Forms.list fs (sameTypeMembers prog f args (Thunk.mk fun _ => Forms.list fs []))
  let argsFor := fun ps => Forms.argsWith fs ps (env.besideLiterals prog args typed)
  if f == typeCall then writtenTypeValue prog f args else
  if let some g := boundName? f then
    boundCall prog env g typed argsFor else
  if f == tupleCall then tupleLiteral prog exp args.length (fun ts => (Forms.list fs ts).map (env.heldElement prog)) else
  if isTemplateName f then env.templateMade prog f (Forms.list fs []) else
  if f == condCall then env.conditional prog exp args (Forms.list fs) else
  if let some r := counterCall? prog env f args.length (Forms.list fs) <|> env.braced prog f exp args.length (Forms.list fs) then r else
  if let some r := env.expectedMember prog exp f args typed (Forms.args fs) <|> env.identity prog f typed then r else
  match callableCall? prog (Forms.args fs) (.place (.var f)) (env.lookup f) with
  | some r => r
  | none =>
    let hidden := (env.lookup f).isSome
    if let some r := (if hidden then none else
      env.conversion prog f typed <|> sharedConversion prog f typed (Forms.args fs)) then r else
    if !hidden && builtinIteration prog f then
      let (es, ts) := typed.get.unzip
      (.call f es, env.iterationType f ts)
    else
    let (base, cands) := if hidden then (f, []) else callCandidates prog f
    let reused := fun ps => Forms.argsWith fs ps (env.reusedArgs prog args typed.get)
    match env.overloadCall prog cands base typed false reused .call with
    | some r => r
    | none =>
    let pad := if hidden then [] else
      instanceDefaults prog (if (calleeStruct prog f).isSome then f ++ ".__init__" else f) args.length
    match if hidden || (inferredCallee prog f).isNone then none else env.genericCall prog f typed.get pad with
    | some (g, ps, r) => (.call g (argsFor ps ++ pad), some r)
    | none =>
    let sig := if hidden then none else (callSig prog f).toOption
    let params := sig.elim (if builtinRange prog f && !hidden then
      rangeParams args.length (rangeElement prog env (typed.get.map (·.1))) else []) (·.params)
    let xs := if cands.length ≥ 2 then reused params
      else if f == "len" && !hidden && sig.isNone then
        match fs with
        | [a] => [borrowedTransfer a.len.get.1]
        | _ => typed.get.map (·.1)
      else if f == "print" && !hidden && builtinPrint prog then env.printArgs prog typed.get
      else if params.isEmpty then typed.get.map (textArg prog f)
      else argsFor params
    (.call (unboundCallee prog f) (xs ++ pad), if hidden then none else
      if builtinRange prog f then env.rangeResult args.length (rangeElement prog env xs)
      else sig.elim (unsignedResult prog f args) (some ·.result))

end MojoGrimoire.Parse
