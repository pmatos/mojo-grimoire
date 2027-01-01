import MojoGrimoire.Core.Syntax

/-!
Parameters that take any number of arguments, `*xs: X` (#1917).

A call that gives `n` arguments to `*xs` is a call of the function that has
`n` parameters of type `X` in that place. So inference replaces such a
declaration by copies of it, one for each number of arguments that the
program's calls give (`MojoGrimoire.Parse.withPacks`). The names here are
those of the parameter, of the copies and of what a copy's body needs. No
program can write them.
-/

namespace MojoGrimoire.Core

/-- The name of the parameter `*x`. -/
def packName (x : Name) : Name := "*" ++ x

/-- The name that the parameter `x` was written with, if it takes any number of
arguments (`packName`). -/
def packOf? (x : Name) : Option Name :=
  if x.startsWith "*" && !x.startsWith "**" then some (x.drop 1).toString else none

/-- The start of the name of the parameter `**k`, and the name of the argument
`**e` of a call. -/
def keywordsMark : Name := "**"

/-- The name that the parameter `x` was written with, if it takes the arguments
given by a name that no other parameter has, `var **x: X`. -/
def keywordsOf? (x : Name) : Option Name :=
  if x.startsWith keywordsMark then some (x.drop 2).toString else none

/-- The function that gives the function `f` of the program, which takes any number of arguments,
as a value of the struct that stands for its type. The name `f`, where it is a value, is a call of it
(`MojoGrimoire.Parse.nameValue`). -/
def valueMaker (f : Name) : Name := "$value of " ++ f

/-- The start of the names of the structs that stand for function types which take any number of arguments
(`MojoGrimoire.Parse.withCalledValues`). -/
def typeMark : Name := "called__"

/-- The parameter of an initializer that converts a function to another type of functions
only where the name of the function stands, never from a variable (#934). -/
def namedFunction : Name := "$function"

/-- The parameter of an initializer that stands for a conversion of a function to another type of functions,
which is chosen and then an error, as `Misbinding.broken` says (#1917). -/
def brokenFunction (changes : Bool) : Name := if changes then "$changing function" else "$broken function"

/-- The start of the names of those structs whose functions take `*xs`. -/
def manyMark : Name := typeMark ++ "many__"

/-- The name of the receiver of the method that calls a function by its value, in the struct of the value's type. -/
def calledSelf : Name := "$called"

/-- What the names of the structs start with that stand for a type of functions with an origin in brackets. -/
def originMark : Name := typeMark ++ "origins__"

/-- Whether the type `t` is a struct that stands for a type of functions (`typeMark`). -/
def calledTy : Ty → Bool
  | .struct s => s.startsWith typeMark
  | _ => false

/-- The name of the parameter `x` in the body of its function. -/
def bareName (x : Name) : Name := ((packOf? x).orElse fun _ => keywordsOf? x).getD x

/-- The parameter of an initializer that the program names `self`, where another name stands for the
value that is made (#1599). -/
def selfParameter : Name := "self__name"

/-- The name by which a call gives an argument to the parameter `x`. -/
def keywordName (x : Name) : Name := if x == selfParameter then "self" else x

/-- The name of the copy of the function `f` for calls that give its `**k` the
arguments named `keys`. -/
def keywordsCopy (f : Name) (keys : List Name) : Name := f ++ keywordsMark ++ ",".intercalate keys

/-- The parameter of such a copy that takes the argument named `key`. -/
def keywordSlot (k key : Name) : Name := k ++ "=" ++ key

/-- The name of the copy of the function `f` that takes `n` arguments for its
`*xs`, or, where `f` is `xs`, of the parameter that takes the one at `n`. -/
def packCopy (f : Name) (n : Nat) : Name := f ++ "*" ++ toString n

/-- The name `n` of a method, or of a copy of one (`packCopy`, `keywordsCopy`), without the index of an
overloaded declaration (`baseName`). -/
def copiedName (n : Name) : Name :=
  let f := (n.takeWhile (· != '*')).toString
  baseName f ++ (n.drop f.length).toString

/-- Whether the parameter `x` of a copy stands for one of the arguments of `*xs`
(`packCopy`). Such a one is destroyed whatever its type. -/
def standsForPack (x : Name) : Bool := x.contains '*' && (keywordsOf? x).isNone

/-- The parameters `ps`, whose names `name` gives, of the copy of a function, with
those that stand for `*xs` before the others but the receiver: a call converts
and copies the arguments for `*xs` first. -/
def packFirst {α : Type} (name : α → Name) (receiver : Bool) (ps : List α) : List α :=
  let (held, ps) := ps.splitAt (if receiver then 1 else 0)
  let (xs, others) := ps.partition fun p => standsForPack (name p)
  held ++ xs ++ others

/-- The parameters `ps`, whose names `name` gives, in the order of the text, where those that stand for `*xs`
come after `i` others (`packFirst`). -/
def packWritten {α : Type} (name : α → Name) (i : Nat) (ps : List α) : List α :=
  let (xs, others) := ps.partition fun p => standsForPack (name p)
  others.take i ++ xs ++ others.drop i

/-- Whether the parameter `x` is `*xs`, or stands for it in the copy for one
argument, which keeps the name of the function. -/
def isPack (x : Name) : Bool := (packOf? x).isSome || x.endsWith "*0"

/-- The type of the parameter `*a: *Ts`, whose arguments have the types that `*Ts`
stands for, one each. -/
def packTy (t : Name) : Ty := .struct ("*" ++ t)

/-- The name `Ts` in the type of a parameter `*a: *Ts` (`packTy`). -/
def packTyName? : Ty → Option Name
  | .struct s => if s.startsWith "*" then some (s.drop 1).toString else none
  | _ => none

/-- The name of the parameter that takes the argument for `*x` at `k`, when each has
a type of its own. -/
def packSlot (x : Name) (k : Nat) : Name := x ++ "*of" ++ toString k

/-- What the name of the parameter for the argument at `i` of a pack starts with in a function type. The text of such
a type is the name of a trait, so it is a name that a program can write. -/
def typedSlot (i : Nat) : Name := s!"__pack{i}_"

/-- The function that gives the arguments of `*xs` as one array, in the copy
`f`: a reference to all of them, which its result names. -/
def gatherName (f : Name) : Name := "$gather " ++ (f.replace "." "*").replace "$" "*o"

/-- Whether `f` is a function that `gatherName` or an instance of one names. -/
def isGather (f : Name) : Bool := f.startsWith "$gather "

/-- The function that `x` refers to an element by, where it may not change
(`gatherName`). -/
def elementName (f : Name) : Name := gatherName f ++ "*one"

/-- The function that names the type of `*xs`, as `repr` writes it, given an
empty array of elements of its type. -/
def packHeadCall : Name := "$packHead"

/-- The name of the type of `xs` as a value. -/
def packTypeName : Name := "VariadicList"

/-- The callee that stands for `*e` among the arguments of a call. It is not the
name of the value that `x, y = e` unpacks (`unpackName`). -/
def unpackCall : Name := "$spread"

end MojoGrimoire.Core
