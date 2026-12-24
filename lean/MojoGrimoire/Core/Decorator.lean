import MojoGrimoire.Core.Equality
import MojoGrimoire.Core.Quick.Names

/-!
The decorators of functions, structs and traits (#1819).

A decorator stands on a line of its own before a declaration. Those that say
how a declaration is compiled change nothing in what a program does, but a
wrong one, or two that disagree, is an error.
-/

namespace MojoGrimoire.Core

/-- An argument of a decorator: a string literal; an integer; a member of
`InlineLevel`, `.never`; any other expression, whose value at compile time is one
(#2048); or, by name, a string, a truth value or the name of a declaration. -/
inductive DecoratorArg where
  | text (s : String)
  | number (n : Int)
  | level (x : Name)
  | value (e : Expr)
  | keyText (k : Name) (s : String)
  | keyBool (k : Name) (b : Bool)
  | keyName (k x : Name)
  deriving BEq

/-- A decorator: its name, and its arguments when it has parentheses. -/
structure Decorator where
  name : Name
  args : Option (List DecoratorArg) := none
  deriving BEq

/-- How much a function is inlined into its callers: as the compiler sees
fit; always; always, and without a trace for a debugger; or never. -/
inductive InlineLevel where
  | automatic
  | always
  | nodebug
  | never
  deriving DecidableEq, Repr

/-- The level that `.x` names. -/
def InlineLevel.ofName? : Name → Option InlineLevel
  | "automatic" => some .automatic
  | "always" => some .always
  | "nodebug" => some .nodebug
  | "never" => some .never
  | _ => none

/-- The level that a decorator gives its function, if it is one that does and
its arguments are right. -/
def Decorator.level? (d : Decorator) : Option InlineLevel :=
  match d.name, d.args with
  | "always_inline", none | "always_inline", some [] => some .always
  | "always_inline", some [.text "nodebug"] => some .nodebug
  | "no_inline", none => some .never
  | "inline", some [.level x] => InlineLevel.ofName? x
  | _, _ => none

/-- The alignment that the decorators `ds` ask for: that of the first `@align`,
a power of two. -/
def alignmentOf (ds : List Decorator) : Nat :=
  (ds.findSome? fun
    | ⟨"align", some [.number n]⟩ => some n.toNat
    | _ => none).getD 1

/-- Whether the decorators `ds` have their function always inlined. -/
def alwaysInlined (ds : List Decorator) : Bool :=
  ds.any fun d => d.level? == some .always || d.level? == some .nodebug

end MojoGrimoire.Core
