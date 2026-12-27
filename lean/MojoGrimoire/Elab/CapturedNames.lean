import MojoGrimoire.Elab.Origins
import MojoGrimoire.Core.Closure

/-!
What a closure captured by reference, in its body (#1594, rule 3 of `tests/sweep/silent-moves/README.md`).

A closure is a struct, whose method `__call__` takes what it captured by reference as parameters
after its own. In the body each of them is a `ref` variable, as one that a statement declares
is, and not a parameter: a value that moves beside it moves into a temporary first.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- The name under which the types of the variables say that `x` is a `ref` variable. -/
def refMark (x : Name) : Name := "&" ++ x

/-- The names of what the closure `c` captures by reference. -/
def heldNames (prog : Program) (c : Name) : List Name :=
  if !isClosureName c then [] else ((findStruct prog c).map (·.fields)).getD [] |>.filterMap fun (x, t) =>
    if t == .struct heldReference then some x else none

/-- The name that the variable `x` has in a closure that captures it, given the names `xs` of what it takes. -/
def nameInside (xs : List Name) (x : Name) : Option Name :=
  [x, capturedName x, "self__c"].find? fun y => xs.contains y && (y != "self__c" || x == "self")

/-- The types of the parameters of `fd`. In the body of a closure, what it captures by reference is a `ref` variable. -/
def bodyEnv (prog : Program) (fd : FunDecl) : TyEnv :=
  let env := fd.params.map fun prm => (prm.name, prm.ty)
  match fd.params with
  | ⟨_, "self", .struct c⟩ :: taken => (heldNames prog c).filterMap (fun x => (nameInside (taken.map (·.name)) x).map (refMark ·, .noneType)) ++ env
  | _ => env

end MojoGrimoire.Elab
