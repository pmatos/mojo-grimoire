import MojoGrimoire.Check.Traits
import MojoGrimoire.Parse.Overloads

/-!
Comparison methods supplied by a struct's traits (#194). Put each default
in the struct alongside its source methods, so operators, named calls and
calls through a trait all find the same declaration. The field comparison
in the default equality is instantiated only when the method is needed.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The defaults available on `sd`, by the traits that it names and those that
they inherit. The two non-strict comparisons use
the strict comparison directly, independently of any override of `__gt__`.
A call through the trait names the implementation of the trait signature,
even when the source also has a method with a different signature. -/
def comparisonDefaults (prog : Program) (sd : StructDecl) : List FunDecl :=
  let t := Ty.struct sd.name
  let params : List Param := [⟨.read, "self", t⟩, ⟨.read, defaultOther, t⟩]
  let method (name : Name) (e : Expr) : FunDecl :=
    { name, params, result := .bool, body := [.ret (some e)] }
  let a := Expr.place (.var "self")
  let b := Expr.place (.var defaultOther)
  let call (m : Name) := Expr.call (methodCallee sd.name m)
  let eqs := [method "__eq__" (.method (.var "self") fieldEquality [b]),
    method "__ne__" (.unary .not (call "__eq__" [a, b]))]
  let ord := [method "__gt__" (call "__lt__" [b, a]),
    method "__le__" (.unary .not (call "__lt__" [b, a])),
    method "__ge__" (.unary .not (call "__lt__" [a, b]))]
  let traits := boundNames prog (prog.structs.length + 1) sd.conformances
  if traits.contains "Comparable" then eqs ++ ord
  else if traits.contains "Equatable" then eqs else []

/-- A matching declaration replaces the default. A method of another
signature remains a candidate for a source call, with the default under
the trait's name. Leave malformed and repeated declarations in place for
their own diagnostics. A trait has no default of its own here. -/
def withDefaults (prog : Program) (sd : StructDecl) : StructDecl :=
  if sd.trait then sd else
  let defaults := (comparisonDefaults prog sd).filter fun d =>
    match sd.methods.filter (·.name == d.name) with
    | [] => true
    | [fd] => (operatorMisfit fd).isNone && !traitComparison sd.name fd
    | _ => false
  let methods := sd.methods.map fun fd =>
    if defaults.any (·.name == fd.name) then { fd with name := overloadName fd.name 1 }
    else fd
  { sd with methods := methods ++ defaults }

/-- Append each supplied method to the recorded member order too, keeping
the source declarations and their order intact. -/
def supplyComparisons (prog : Program) : Program :=
  let structs := prog.structs.map (withDefaults prog)
  let order := prog.order.map fun
    | .func i => .func i
    | .struct i ms =>
      match prog.structs[i]?, structs[i]? with
      | some sd, some expanded =>
        let start := sd.methods.length
        .struct i (ms ++ (List.range' start (expanded.methods.length - start)).map .method)
      | _, _ => .struct i ms
  { prog with structs, order }

/-- Pick between a default and a differently shaped source declaration.
The receiver here is the one being considered in either direction. A call
without those two candidates keeps that lookup's result. -/
def TyEnv.comparisonTarget (prog : Program) (env : TyEnv) (s : Name) (fd : FunDecl)
    (reflected : Bool) (a b : Expr × Option Ty) : FunDecl :=
  if !suppliedComparison fd then fd else
  let cands := methodCandidates prog (.struct s) fd.name
  if cands.length < 2 then fd else
    let args := if reflected then [b, a] else [a, b]
    match pickOverload prog (args.map fun (e, t) => env.resArg prog e t) cands with
    | .one c => c.fd
    | .ambiguous => { fd with name := ambiguousName fd.name }
    | .noneFit => { fd with name := operatorNoMatch fd.name }

end MojoGrimoire.Parse
