import MojoGrimoire.Parse.InferStmt
import MojoGrimoire.Parse.TemplateParts

/-!
A t-string that a variable holds (#1820), as statements.

`var m = t"{x} {f()}"` binds a hidden reference to `x` and a hidden variable to
the value of `f()`, in the order of the text, and then declares `m`, whose type
names them. Calls that only read these parts stand for the t-string that is
made: they are a use of each. What writes `m` reads them again. So a later change of `x` shows, `m`
keeps what it refers to alive, and what ends a reference to `x` ends the use of
`m`.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The variable that the statement `s` declares with a t-string, whose calls
are bound, and the parts of the t-string. One that nothing keeps has a hidden
variable. -/
def TyEnv.templateDecl? (env : TyEnv) (hidden : Name) (s : Stmt) : Option (Name × List WrittenPart) := do
  let (x, e) ← match s with
    | .decl x .unknown (some e@(.call ..)) => some (x, e)
    | .expr e@(.call ..) | .discard e@(.call ..) => some (hidden, e)
    | _ => none
  return (x, ← env.templateArg e)

/-- The statements that the declaration `s` of a t-string is, and the types in
scope after them, given `infer`, which infers a statement. -/
def TyEnv.templateLines (prog : Program) (env : TyEnv) (infer : TyEnv → Stmt → List Stmt × TyEnv)
    (s : Stmt) : Option (List Stmt × TyEnv) := do
  let k := env.vars.length
  let (m, parts) ← env.templateDecl? s!"$unused{k}" s
  let run (st : List Stmt × TyEnv) (s : Stmt) :=
    let (ss, env) := infer st.2 s
    (st.1 ++ ss, env)
  let line (x : Name) (e : Expr) : Stmt :=
    let (e', t) := inferExpr prog env .unknown e
    let value := match e with
      | .place p => t.any (byValueIn prog) && env.fixed.contains (MojoGrimoire.Check.splitPlace p).1 && !env.localRefs.contains (MojoGrimoire.Check.splitPlace p).1
      | _ => false
    if value then .decl x .unknown (some e) else if e matches .place _ || env.refResult prog e' || t.any isView then .refDecl x e else .decl x .unknown (some e)
  let named := parts.zipIdx.map fun ((e, _), i) => (templatePart k i, e)
  let made := named.foldl (init := ([], env)) fun st (x, e) => run st (line x e)
  let wrong := parts.any fun (e, hole) => hole &&
    !(inferExpr prog env .unknown e).2.all (fun t => t == .unknown || printable prog t)
  let holds (stage : Nat) (made : List Stmt × TyEnv) :=
    let held := named.filterMap fun (x, e) =>
      if e matches .str _ then none else do
        let t ← made.2.lookup x
        guard ((if !(e matches .place _) then 0 else if !byValueIn prog t then 1 else 2) == stage)
        pure (x, t)
    let held := held.filter fun (_, t) => !isView t && t != .unknown && !(Ty.structNames t).any isTemplateName
    if held.isEmpty then made else
      run made (.expr (.call (functionName "hold" (held.map (Print.tyText ·.2))) (held.map (.place <| .var ·.1))))
  -- What the t-string holds dies before what it refers to, and a value that an
  -- argument takes by value would let go of its variable before the call.
  let made := holds 2 (holds 1 (holds 0 made))
  let made := if wrong then run made (.expr (.call (noMatchName (methodCallee templateName "__init__")) [])) else made
  let t := heldTemplate k parts.length
  return run made (.decl m (.struct t) (some (.call t [])))

end MojoGrimoire.Parse
