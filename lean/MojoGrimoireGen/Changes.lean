import MojoGrimoireGen.Checksum
import MojoGrimoire.Core.Decorator

/-!
Additions to a program, which the mutations of `MojoGrimoireGen.Reject` make,
and the mutations that a decorator has rejected (#1819):
`invalidDecorator` by a function with `@staticmethod` that is no method,
`inlinedRecursion` by a function that is always inlined and calls itself, and
`unavailableFunction` by a call of an `@unavailable` one.
-/

namespace MojoGrimoireGen.Reject

open MojoGrimoire MojoGrimoire.Core

/-- `prog` with its declarations in the default order, after one was added
or changed. -/
def reorder (prog : Program) : Program := { prog with order := { prog with order := [] }.declOrder }

/-- `prog` with the statements `ss` at the end of `main`. -/
def atEnd (prog : Program) (ss : List Stmt) : Program :=
  { prog with funs := prog.funs.map fun fd =>
      if fd.name == "main" then { fd with body := fd.body ++ ss } else fd }

/-- `prog` with the function `fd` added before `main`. -/
def addFun (prog : Program) (fd : FunDecl) : Program :=
  let (mains, others) := prog.funs.partition (·.name == "main")
  reorder { prog with funs := others ++ [fd] ++ mains }

/-- `prog` with the function `mf` of the body `body`, on which the decorator
`d` stands. -/
def addDecorated (prog : Program) (d : Decorator) (body : List Stmt) : Program :=
  let p := addFun prog ⟨"mf", [], .noneType, body, none, false⟩
  { p with decorators := p.decorators ++ [("mf", [d])] }

/-- A decorator that makes the program rejected with each class that only
decorators have. -/
def decorated : List (String × (Program → Program)) := [
  ("invalidDecorator", fun p => addDecorated p ⟨"staticmethod", none⟩ [.pass]),
  ("inlinedRecursion", fun p =>
    let call : Stmt := .expr (.call "mf" [])
    atEnd (addDecorated p ⟨"always_inline", none⟩ [call]) [call]),
  ("unavailableFunction", fun p =>
    atEnd (addDecorated p ⟨"unavailable", some [.text "m"]⟩ [.pass]) [.expr (.call "mf" [])])]

end MojoGrimoireGen.Reject
