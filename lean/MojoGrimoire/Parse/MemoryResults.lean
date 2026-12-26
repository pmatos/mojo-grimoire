import MojoGrimoire.Check.Generics
import MojoGrimoire.Core.Library
import MojoGrimoire.Elab.TryEarly
import MojoGrimoire.Parse.Dispatch

/-!
Which calls give their result in memory (#1770).

A value of a type such as `Int` is passed in registers, and what a call gives of
it too. But a function whose result is declared of a type that a parameter in
brackets gives writes it to memory, whatever the type is in the call, and so
does a function that raises. A `ref` parameter tells the two apart: a value in
memory does not convert to its type (`MojoGrimoire.Parse.TyEnv.inferPassed`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The functions of the library whose result has the type of their argument,
which may be any. -/
def genericResults : List Name := ["abs", "round", "floor", "ceil", "trunc"]

/-- Whether a call of the function `f` of the library with `n` arguments gives
its result in memory: that of `min` or `max` of several values is declared for
any type. -/
def libraryInMemory (f : Name) (n : Nat) : Bool :=
  (libraryFunction? f).any fun (g, _) => genericResults.contains g || (g == "min" || g == "max") && n > 2

/-- The methods of the library's types that give a value of the type of what the
type holds. -/
def heldResults : List Name :=
  ["pop", "popleft", "or_else", "take", "unsafe_take", "unwrap", "replace", "reap_key", "reap_value"]

/-- Whether the instance `f` of a generic function gives a value of one of its
type parameters. -/
def parameterResult (prog : Program) (f : Name) : Bool :=
  ((decodeInstance f).bind fun (g, _) => (genericDecl prog g).map fun fd => (g, fd.result)).any fun (g, t) =>
    (archetypesOf prog g).any (Ty.struct · == t)

/-- Whether the method `m` of a value of the type `t` gives its result in
memory. -/
def methodInMemory (prog : Program) (t : Option Ty) (m : Name) : Bool :=
  let held := match t with
    | some (.struct s) => isAppliedName s
    | _ => true
  held && heldResults.contains (baseName m) ||
    (declaredMethod prog t m).any fun (_, fd) => fd.effect == .mayRaise || fd.origin.isSome

/-- Whether the value `e` is in memory: that of a place, moved or not, or what a
call gives there, also a reference to one, and one of two places. -/
def TyEnv.resultInMemory (prog : Program) (env : TyEnv) (e : Expr) : Bool :=
  match e with
  | .method p m _ => methodInMemory prog (env.placeTy prog p) m
  -- The value of a conditional, which a hidden variable holds, is no place.
  | .place p => !isCondValue p
  | .transfer p => !isCondValue (.transferred p)
  | .call "$if" [_, .place _, .place _] => true
  | .call f es =>
    libraryInMemory f es.length || parameterResult prog f || MojoGrimoire.Elab.callRaises prog f ||
      (callSig prog f).toOption.any (·.origin.isSome) ||
      (calleeMethod f).any fun (s, m, _) => methodInMemory prog (some (.struct s)) m
  | _ => false

/-- Whether the value `r`, with its type, is in memory (`TyEnv.resultInMemory`).
A tuple always is. -/
def TyEnv.inMemory (prog : Program) (env : TyEnv) (r : Expr × Option Ty) : Bool :=
  r.2.any isTupleTy || env.resultInMemory prog r.1

end MojoGrimoire.Parse
