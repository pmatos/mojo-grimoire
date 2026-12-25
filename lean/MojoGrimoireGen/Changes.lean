import MojoGrimoireGen.Checksum
import MojoGrimoire.Core.DeclOrder
import MojoGrimoire.Core.Decorator

/-!
Additions to a program, which the mutations of `MojoGrimoireGen.Reject` make,
the mutations that a decorator has rejected (#1819):
`invalidDecorator` by a function with `@staticmethod` that is no method,
`inlinedRecursion` by a function that is always inlined and calls itself, and
`unavailableFunction` by a call of an `@unavailable` one;
`badUnpack` by `*0` in a call of a function with one parameter (#1917); and
those that the handlers of a `try` have rejected (#1918): `unhandledError` by a
call that raises an `Int` where the only handler takes a `Bool`, and
`noCommonError` by two calls that raise an `Int` and a struct that is not
printable where one handler takes both.
-/

namespace MojoGrimoireGen.Reject

open MojoGrimoire MojoGrimoire.Core

/-- `prog` with its declarations in the default order, after one was added
or changed. -/
def reorder (prog : Program) : Program := { prog with order := { prog with order := [] }.declOrder }

/-- `prog` with the struct `sd` added after its own. -/
def addStruct (prog : Program) (sd : StructDecl) : Program :=
  reorder { prog with structs := prog.structs ++ [sd] }

/-- A `@fieldwise_init` struct of the fields `fields`, copied as `c`. -/
def plainStruct (name : Name) (fields : List (Name × Ty)) (c : Copying := .none) : StructDecl :=
  { name, fields, copying := c, fieldwiseInit := true, init := none, deinit := none, methods := [],
    conformances := copyingTraits c }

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

/-- An error that makes the program rejected with the class that only `*e` in a call
has. -/
def unpacked : List (String × (Program → Program)) := [
  ("badUnpack", fun p =>
    atEnd (addFun p ⟨"mf", [⟨.read, "a", .int⟩], .noneType, [.pass], none, false⟩)
      [.expr (.call "mf" [.call unpackCall [.int 0]])])]

/-- `prog` with the function `f`, which raises errors of the type `t`. -/
def addRaising (prog : Program) (f : Name) (t : Ty) : Program :=
  addFun prog ⟨f, [], .noneType, [.whileLoop (.bool true) [.pass]], none, .error t⟩

/-- Errors that make the program rejected with each class that only the handlers
of a `try` have. -/
def mishandled : List (String × (Program → Program)) := [
  ("unhandledError", fun p =>
    atEnd (addRaising p "mf" .int) [.ifElse (.call "$try" []) [.expr (.call "mf" [])]
      [.ifElse (.call "$except" [typeOperand .bool]) [.pass] []]]),
  ("noCommonError", fun p =>
    atEnd (addRaising (addRaising (addStruct p (plainStruct "M1" [("a", .int)])) "mf" .int) "mg" (.struct "M1"))
      [.ifElse (.call "$try" []) [.expr (.call "mf" []), .expr (.call "mg" [])] [.pass]])]

end MojoGrimoireGen.Reject
