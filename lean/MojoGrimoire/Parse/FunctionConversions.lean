import MojoGrimoire.Check.FnTypes
import MojoGrimoire.Core.Pack
import MojoGrimoire.Core.Raising
import MojoGrimoire.Core.ReferenceResult
import MojoGrimoire.Parse.CallNames

/-!
Which types of functions that stand for structs convert to one another (#1917).

A function that takes `*xs` or `**k`, or returns a reference, converts to a type in the
place of its own as other functions do (`fnParamsConvert`, `sameShape`). The names of parameters that
also take an argument by position, that of `*xs`, and default values never matter. Where nothing else differs,
every value of the one type converts to the other. Otherwise only the name of a function does, so
that a function in a variable is an error there. Some conversions of a name are an error too, once they are chosen:
to a type with `*xs`, since the function would give all its arguments for `*xs` on as one value; to one whose result is a
reference and that may raise; and from a type that names one with `*xs` inside a collection.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The parameters `ps` of a function type, with one name for `*xs` whatever its own. With `plain`, of the
other names only those that a call must write are left and that of `**k`, and no default value. -/
def FnParams.unnamedPacks (plain : Bool) : FnParams → FnParams
  | .nil => .nil
  | .cons x c t ps =>
    if x == some raisesName then .cons x c t (FnParams.unnamedPacks plain ps) else
    let p := typeFormal x
    let x := match p.kind with
      | .variadic => { p with name := "$xs", default := none }.encode
      | .keywords => { p with name := bareName p.name, default := none }.encode
      | .keyword => if plain then ({ p with default := none } : Formal).encode else x
      | _ => if plain then none else x
    .cons x c t (FnParams.unnamedPacks plain ps)

/-- The type of functions with the parameters `ps`, the result `r` and the effect `effect` that says all that
matters for which struct stands for it, or, with `plain`, for which others convert to it. -/
def packType (plain : Bool) (ps : FnParams) (r : Ty) (effect : Effect) : Ty :=
  .fn (FnParams.unnamedPacks plain ps) (resultByPosition (ps.formals.map (bareName ·.name)) r) effect

/-- How the functions of one type convert to another: each of them, whatever holds it; only
one that its name gives; or none, though the conversion is chosen, since the function that it makes would be
wrong: it changes a value that cannot change where `changes` says so, and otherwise gives or returns one of
another type. -/
inductive FunctionConversion where
  | always
  | named
  | broken (changes : Bool)
  deriving BEq, Repr

/-- The parameter for `*xs` of a function type with the parameters `ps`: its convention. -/
def packConv? (ps : FnParams) : Option Conv :=
  ps.toList.findSome? fun (x, c, _) => if (typeFormal x).kind == .variadic then some c else none

mutual
/-- Whether the type `t` is or names a type of functions that take `*xs`. With `boxed`, only one inside a list or
another collection counts. A type of tuples or of optional values is written as a function type too. -/
def Ty.namesMany (boxed : Bool) : Ty → Bool
  | .list t | .array t _ => Ty.namesMany false t
  | .fn ps r _ =>
    let boxed := boxed && (appliedGeneric? r).isNone
    !boxed && (packConv? ps).isSome || FnParams.nameMany boxed ps || Ty.namesMany boxed r
  | .struct s => !boxed && s.startsWith manyMark
  | _ => false

/-- Whether one of the parameters `ps` has such a type (`Ty.namesMany`). `**k` is a collection. -/
def FnParams.nameMany (boxed : Bool) : FnParams → Bool
  | .nil => false
  | .cons x _ t ps =>
    Ty.namesMany (boxed && (typeFormal x).kind != .keywords) t || FnParams.nameMany boxed ps
end

/-- Whether the type `t` of functions names, in a parameter or its result, a type of functions that take
`*xs`. The type that a function has by itself is then the same as none that a program writes. With `boxed`,
only such a type inside a collection counts. -/
def holdsMany (t : Ty) (boxed : Bool := false) : Bool :=
  match t with
  | .fn ps r _ => FnParams.nameMany boxed ps || Ty.namesMany boxed r
  | _ => false

/-- Whether a function with the parameters `ps` and the result `r` can be called where one with the parameters
`qs` and the result `s` is expected. -/
def callsConvert (ps qs : FnParams) (r s : Ty) : Bool :=
  let convs (ps : FnParams) := ps.toList.map (·.2.1)
  packConv? ps == packConv? qs && fnParamsConvert ps qs && (sameShape r s || resultConverts r s) &&
    rootsConvert (convs ps) (convs qs) r s

/-- How functions of the type `t` convert to the type `u`, if they do. The convention of `*xs` is the same in both. With
`own`, both are types that functions have by themselves, which differ only in names. -/
def conversion? (t u : Ty) (own : Bool := false) : Option FunctionConversion :=
  match t, u with
  | .fn ps r e, .fn qs s f => match packType true ps r e, packType true qs s f with
    | .fn ps r e, .fn qs s f =>
      if ps == qs && r == s && e == f && (own || !holdsMany t) then some .always
      else if e == f && callsConvert ps qs r s || e == .plain && f == .mayRaise && callsConvert ps qs.unraised r s then
        match packConv? qs with
        | some c => some (.broken (c == .mutable))
        | none =>
          let wrong := holdsMany t true || f == .mayRaise && (referenceResult? s).isSome
          some (if wrong then .broken false else .named)
      else none
    | _, _ => none
  | _, _ => none

/-- Whether functions of the type `t` can stand where one of the type `u` is expected. -/
def typeConverts (t u : Ty) : Bool := conversion? t u matches some .always | some .named

/-- The name of the parameter of the initializer that stands for the conversion `c`. -/
def FunctionConversion.parameter : FunctionConversion → Name
  | .always => "other"
  | .named => namedFunction
  | .broken changes => brokenFunction changes

end MojoGrimoire.Parse
