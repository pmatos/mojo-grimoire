import MojoGrimoireProofs.Soundness.InitializerRecursion

/-!
Construction with nested branches, loops, calls and early returns. The first
write to an empty receiver may install a fieldwise construction. A scalar
write may use an initialized field of the receiver and may overwrite an
earlier write. The grammar imposes no initialization or exit test of its
own. Those facts come from the successful validation of the body.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Interp

/-- Receiver and parameter writes, conditional blocks and loops. Both arms
inherit the input freshness. After a branch or in a loop a write cannot
rely on the receiver being entirely empty. Unreachable suffixes use the
same grammar as other blocks. A value return can supply a copy
or call the same initializer recursively with scalar expressions and
forwarded borrows. -/
inductive InitializerWrites (prog : Program) (name : Name) (ps : List Param) : Bool → List Stmt → Prop where
  | nil {fresh} : InitializerWrites prog name ps fresh []
  | ret {fresh tail} (rest : InitializerWrites prog name ps fresh tail) :
      InitializerWrites prog name ps fresh (.ret none :: tail)
  | copy {fresh x tail} (source : x = "self" ∨ ⟨.read, x, .struct name⟩ ∈ ps)
      (rest : InitializerWrites prog name ps fresh tail) :
      InitializerWrites prog name ps fresh (.ret (some (.copy (.var x))) :: tail)
  | recur {fresh args tail} (fragment : OpFunctions prog)
      (ordinary : ∀ p ∈ ps, (scalarParam p = true ∨ structParam prog p = true) ∧ isTempName p.name = false)
      (each : ∀ a ∈ args, initializerBorrow prog name ps a = false → InitializerExpr prog name ps a)
      (forwards : initializerForward prog name ps args ps = true)
      (fields : ∀ a prm, (a, prm) ∈ args.zip ps → prm.conv = .mutable → ∀ q g, a ≠ .place (.field q g))
      (rest : InitializerWrites prog name ps fresh tail) :
      InitializerWrites prog name ps fresh (.ret (some (.call name args)) :: tail)
  | param {fresh p e body} (mem : p ∈ ps) (mutableParam : p.conv = .mutable)
      (sc : scalarParam p = true) (source : InitializerSource prog name ps fresh e p.ty)
      (tail : InitializerWrites prog name ps fresh body) :
      InitializerWrites prog name ps fresh (.assign (.var p.name) e :: body)
  | cons {fresh p e t body} (path : ReceiverField prog name p t)
      (source : InitializerSource prog name ps fresh e t)
      (tail : InitializerWrites prog name ps false body) :
      InitializerWrites prog name ps fresh (.assign p e :: body)
  | branch {fresh c yes no tail} (test : InitializerSource prog name ps fresh c .bool)
      (left : InitializerWrites prog name ps fresh yes) (right : InitializerWrites prog name ps fresh no)
      (rest : InitializerWrites prog name ps false tail) :
      InitializerWrites prog name ps fresh (.ifElse c yes no :: tail)
  | loop {fresh c body tail} (test : InitializerSource prog name ps false c .bool)
      (inner : InitializerWrites prog name ps false body) (rest : InitializerWrites prog name ps false tail) :
      InitializerWrites prog name ps fresh (.whileLoop c body :: tail)

variable {prog : Program} {name : Name} {ps : List Param} {fresh : Bool}
  {s last : Check.State} {receiver : VarState} {m : Machine} {rest : Env} {loc : Nat}
  {val : Value} {fd : FunDecl} {body : List Stmt}

end MojoGrimoire.Soundness
