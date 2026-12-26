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
`InlineLevel`, `.never`; an expression in `@inline`, whose value at compile time is
one (#2048), or in `abi(…)`; or, by name, a string, a truth value or the name of a
declaration. Any other expression is kept as the names in it, and by name as no
more than that. -/
inductive DecoratorArg where
  | text (s : String)
  | number (n : Int)
  | level (x : Name)
  | value (e : Expr)
  | keyText (k : Name) (s : String)
  | keyBool (k : Name) (b : Bool)
  | keyName (k x : Name)
  | other (names : List Name)
  | keyOther (k : Name)
  deriving BEq

/-- A decorator: its name, and its arguments when it has parentheses. -/
structure Decorator where
  name : Name
  args : Option (List DecoratorArg) := none
  deriving BEq

/-- The decorator `d` without the names `xs` in its arguments, which are known where
it stands. -/
def Decorator.knowing (d : Decorator) (xs : List Name) : Decorator :=
  { d with args := d.args.map (·.map fun
      | .other ys => .other (ys.filter (!xs.contains ·))
      | a => a) }

/-- The name of a decorator that is another expression than a name with or without
arguments (#1600), which only a struct, an `enum`, a `union` or a trait may have. Its
arguments are the names in it that are no constants, and the attribute read when it is
`x.a`. No program can write this name. -/
def expressionDecorator : Name := "$expression"

/-- The name in place of `expressionDecorator` for a call `x.f(…)` and for a constant alone,
which a function may have too. -/
def calledDecorator : Name := "$called"

/-- The name of what stands among the decorators of a function for the value of its `abi(…)`, an
expression of the type `CallingConvention`, and then for the member that this is (#1907). No program
can write it. -/
def abiDecorator : Name := "$abi"

/-- How much a function is inlined into its callers: as the compiler sees
fit; always; always, and without a trace for a debugger; always, by evaluating it
itself, `"builtin"`; or never. -/
inductive InlineLevel where
  | automatic
  | always
  | nodebug
  | builtin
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
  | "always_inline", some [.text "builtin"] => some .builtin
  | "no_inline", none => some .never
  | "inline", some [.level x] => InlineLevel.ofName? x
  | _, _ => none

/-- What stands among the decorators of a function whose body, as written, does not
fit them. That of an `@unavailable` one is `...`, and that of one with
`@always_inline("builtin")` has no `if`, no augmented assignment and no literal of a
`Float64`. No program can write its name. -/
def unfitBody : Decorator := { name := "$unfit" }

/-- What the key of the decorators of a constant starts with. -/
def constantKeyStart : Name := "comptime "

/-- The key under which a program keeps the decorators of the constant `x` of the
file, or of the struct or trait `owner`. -/
def constantKey (owner : Option Name) (x : Name) : Name :=
  constantKeyStart ++ (owner.map (· ++ ".")).getD "" ++ x

/-- The alignment that the decorators `ds` ask for: that of the first `@align`,
a power of two. One that is computed is not known here. -/
def alignmentOf (ds : List Decorator) : Option Nat :=
  match ds.find? (·.name == "align") with
  | none => some 1
  | some ⟨_, some [.number n]⟩ => some n.toNat
  | some _ => none

/-- Whether the decorators `ds` have their function always inlined. -/
def alwaysInlined (ds : List Decorator) : Bool :=
  ds.any fun d => d.level? == some .always || d.level? == some .nodebug

end MojoGrimoire.Core
