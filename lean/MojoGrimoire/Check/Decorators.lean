import MojoGrimoire.Check.Errors
import MojoGrimoire.Check.PreludeNames

/-!
The errors of decorators (#1819, `tests/sweep/small-forms/README.md`).

A decorator that the language knows is checked with the signature of its
function, or with the declaration of its struct or trait, the last one written
first. An unknown one is an error of its own, which comes later: where the body
of the function would be checked.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- What a decorator stands on. -/
inductive Decorated where
  | function
  | method
  | struct
  | trait
  deriving DecidableEq

/-- The number of the arguments of a decorator, 0 without parentheses. -/
def argCount (d : Decorator) : Nat := (d.args.getD []).length

/-- Checks the arguments of `@deprecated`: a reason, a string, or `use=f`,
the declaration to use in its place. `declares` says whether a name is a
declaration. -/
def checkDeprecated (declares : Name → Bool) (d : Decorator) : Except CheckError Unit :=
  match d.args with
  | none => throw (.unclassed "`@deprecated` with no reason")
  | some [.text _] | some [.keyText "reason" _] => pure ()
  | some [.keyName "use" f] =>
    if declares f then pure () else throw (.unclassed s!"`@deprecated` that names no declaration, `{f}`")
  | some [_] => throw (.unclassed "`@deprecated` with a reason that is no string")
  | some _ => throw (.unclassed "`@deprecated` with other than one argument")

/-- Checks one decorator that gives an inline level, given the level `level`
that those after it gave: its arguments, and that it gives the same. -/
def checkLevel (level : Option InlineLevel) (d : Decorator) : Except CheckError (Option InlineLevel) := do
  let some new := d.level? | match d.args with
    | some [.level x] => throw (.unknownAttribute "InlineLevel" x)
    | _ => throw (.unclassed s!"`@{d.name}` with wrong arguments")
  if level.any (· != new) then throw (.unclassed "two inline levels")
  pure (some new)

/-- Checks one decorator of a function or a method that the language knows,
given the inline level of those after it. -/
def checkFunctionDecorator (method generic : Bool) (declares : Name → Bool) (level : Option InlineLevel)
    (d : Decorator) : Except CheckError (Option InlineLevel) := do
  match d.name with
  | "always_inline" | "no_inline" | "inline" => return ← checkLevel level d
  | "deprecated" => checkDeprecated declares d
  | "doc_hidden" => if argCount d > 0 then throw (.arityMismatch d.name 0 (argCount d))
  | "export" =>
    if generic then throw (.unclassed "`@export` of a function with parameters in brackets")
    unless d.args matches none | some [] | some [.text _] do throw (.unclassed "`@export` with no name for a symbol")
  | "staticmethod" =>
    if !method then throw (.unclassed "`@staticmethod` on a function that is no method")
    if d.args.isSome then throw (.unclassed "`@staticmethod` with arguments")
  | "implicit" => throw (.unclassed "`@implicit` on what is no initializer")
  | "parameter" => throw (.unclassed "`@parameter` on a function")
  | _ => pure ()
  return level

/-- Checks one decorator of a struct that the language knows. The alignment of
`@align` is a power of two. -/
def checkStructDecorator (declares : Name → Bool) (d : Decorator) : Except CheckError Unit := do
  match d.name, d.args with
  | "deprecated", _ => checkDeprecated declares d
  | "doc_hidden", _ => if argCount d > 0 then throw (.arityMismatch d.name 0 (argCount d))
  | "fieldwise_init", _ => throw (.duplicate "__init__")
  | "register_passable", _ => throw (.unclassed "`@register_passable`, which the trait of that name replaces")
  | "align", some [.number n] =>
    unless n > 0 && 2 ^ n.toNat.log2 == n.toNat do throw (.unclassed "an alignment that is no power of two")
  | "align", some [.text _] => throw (.missingMethod .string "__mlir_index__")
  | "align", _ => throw (.unclassed "`@align` with other than one argument")
  | _, _ => pure ()

/-- Checks the decorators `ds`, in the order written, that the language knows
on what `on` says, the last first. A trait takes only `@deprecated`. -/
def checkDecorators (on : Decorated) (generic : Bool) (declares : Name → Bool) (ds : List Decorator) :
    Except CheckError Unit :=
  match on with
  | .function | .method => do
    let _ ← ds.reverse.foldlM (checkFunctionDecorator (on == .method) generic declares) none
  | .struct => ds.reverse.forM (checkStructDecorator declares)
  | .trait => ds.reverse.forM fun d =>
    if d.name == "deprecated" then checkDeprecated declares d else throw (.unclassed s!"`@{d.name}` on a trait")

/-- The decorators that the language knows on what `on` says. -/
def knownDecorators : Decorated → List Name
  | .function | .method => ["always_inline", "no_inline", "inline", "deprecated", "doc_hidden", "export",
      "staticmethod", "implicit", "parameter"]
  | .struct => ["deprecated", "doc_hidden", "fieldwise_init", "align", "register_passable"]
  | .trait => ["deprecated"]

/-- Rejects the last of the decorators `ds` that the language does not know on
what `on` says: its name is unknown, unless something is declared by it. -/
def checkUnknownDecorators (on : Decorated) (declares : Name → Bool) (ds : List Decorator) : Except CheckError Unit :=
  match ds.reverse.find? fun d => !(knownDecorators on).contains d.name with
  | none => pure ()
  | some d =>
    throw (if declares d.name then .unclassed s!"`{d.name}` is no decorator" else .unknownVariable d.name)

/-- The name `x`, reversed, without the brackets that `depth` of its `]` have
opened. -/
def dropBrackets : Nat → List Char → List Char
  | d, ']' :: x => dropBrackets (d + 1) x
  | 1, '[' :: x => x
  | d + 1, '[' :: x => dropBrackets d x
  | 0, x => x
  | d, _ :: x => dropBrackets d x
  | _, [] => []

/-- The decorators of the declaration that the program keeps under `key`: a
struct's name, a function's or `S.m`. An instance of a generic function has
those of its function. -/
def decoratorsOf (prog : Program) (key : Name) : List Decorator :=
  if prog.decorators.isEmpty then [] else
  match prog.decorators.lookup key with
  | some ds => ds
  | none =>
    if key.endsWith "]" then
      (prog.decorators.lookup (String.ofList (dropBrackets 0 key.toList.reverse).reverse)).getD []
    else []

/-- Whether `x` names something: a declaration of the program or of the
prelude. In a program of several files every name is taken as one, since
its declarations have other names there. -/
def declaresName (prog : Program) (x : Name) : Bool :=
  !prog.mark.isEmpty || prog.structs.any (·.name == x) || prog.funs.any (baseName ·.name == x) ||
    preludeTraits.contains x || preludeNonTraits.contains x

/-- Checks the decorators of the declaration under `key` that the language
knows on what `on` says (`checkDecorators`). -/
def decoratorErrors (prog : Program) (on : Decorated) (key : Name) : Except CheckError Unit :=
  match decoratorsOf prog key with
  | [] => pure ()
  | ds => checkDecorators on (prog.generics.any (·.1 == key)) (declaresName prog) ds

/-- Checks that the language knows the decorators of the declaration under
`key` (`checkUnknownDecorators`). -/
def unknownDecorators (prog : Program) (on : Decorated) (key : Name) : Except CheckError Unit :=
  match decoratorsOf prog key with
  | [] => pure ()
  | ds => checkUnknownDecorators on (declaresName prog) ds

/-- Checks the decorators of the declaration under `key`, those that the
language knows (`decoratorErrors`) and then the others
(`unknownDecorators`). -/
def allDecorators (prog : Program) (on : Decorated) (key : Name) : Except CheckError Unit :=
  decoratorErrors prog on key *> unknownDecorators prog on key

end MojoGrimoire.Check
