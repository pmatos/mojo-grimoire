import MojoGrimoire.Check.Errors

/-!
The name that stands for a method of a value where it is not called, as in
`var f = v.m` (#1821). `MojoGrimoire.Parse.MethodReferences` writes it.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The name that the method `m` of a value of the type `t` has where it is not
called: it is no value before something chooses what it is, as the name of several
functions is not (`ambiguousName`). The name starts with a period, and with two when
the value has several methods named `m`. The name of a struct `t` follows it. -/
def methodReference (only : Bool) (t : Ty) (m : Name) : Name :=
  let owner := match t with
    | .struct s => "." ++ s
    | _ => ""
  ambiguousName ((if only then "." else "..") ++ m ++ owner)

/-- The method that `f` stands for (`methodReference`), and the struct whose value
has it, if that is one. -/
def referencedMethod? (f : Name) : Option (Name × Option Name) :=
  let r := markedBaseName f
  if !isAmbiguousName f || !r.startsWith "." then none else
    let named := r.toList.dropWhile (· == '.')
    let m := named.takeWhile (· != '.')
    let owner := String.ofList (named.drop (m.length + 1))
    some (String.ofList m, if owner.isEmpty then none else some owner)

/-- The error of the method that `f` stands for (`methodReference`), if it stands
for one, where nothing chooses what it is: the only method of a name is a closure
over its owner (`unsupportedBoundMethod`), and one of several is `ambiguousCall`. -/
def referenceError? (f : Name) : Option CheckError :=
  (referencedMethod? f).map fun (m, _) => if f.startsWith ".." then .ambiguousCall m else .unsupportedBoundMethod m

end MojoGrimoire.Check
