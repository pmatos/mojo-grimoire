import MojoGrimoire.Check.Env
import MojoGrimoire.Check.LibraryNames
import MojoGrimoire.Check.PreludeNames

/-!
The values in the index of a written origin, `origin_of(xs[q.at(i) + 1])`, and the functions and methods that it calls
(#1822). `MojoGrimoire.Check.OriginIndex` gives the type of the index.

The type of a literal number, and of what operators make of literals alone, is `none`: it converts to any number.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- What the variables in the place of an index are: the type of each, and whether the program may change it there. -/
abbrev IndexScope := Name → Option (Ty × Bool)

/-- Whether the name `x`, written where an origin is expected, names what has no place: a literal
(`MojoGrimoire.Parse.literalOrigin?`), or a type or a function of the program or of the library. -/
def namesNoPlace (prog : Program) (x : Name) : Bool :=
  !Name.isIdentifier x || ["True", "False", "None"].contains x || preludeNames.contains x ||
    (findStruct prog x).isSome || (findFun prog x).isSome

/-- A value in an index: its type, whether the program may change it, and, as the argument of a call, its keyword or
`""`. -/
structure IndexValue where
  ty : Option Ty
  can : Bool := false
  keyword : Name := ""

/-- What has no value, such as the name of a type, or is never a number, such as a tuple. -/
def noIndexValue : IndexValue := { ty := some .noneType }

/-- Whether the type `t` is that of a list of literal numbers, whose elements have no type yet. The library also takes
one for a number. -/
def shownNumbers (t : Option Ty) : Bool := t matches some (.array .unknown _)

/-- Whether a value of type `t` converts to a number of any type: a number, or a list of literal ones. -/
def numeric (t : Option Ty) : Bool := t.all Ty.isNum || shownNumbers t

/-- Whether a value of type `t` converts to the type `u`. -/
def fitsType (t : Option Ty) (u : Ty) : Bool :=
  match t with
  | none | some (.array .unknown _) => u.isNum
  | some t => t == u || t == .string && isTextSpan u

/-- The type of an element that a number leads to in a value of type `t`. -/
def countedElem : Ty → Except CheckError Ty
  | .num t => pure (.num t)
  | .string => throw .ambiguousStringIndex
  | .list t | .array t _ | .listIter t (.view _) | .listIter t (.held ..) => pure t
  | _ => throw (.noMatchingMethod "__getitem__")

/-- The type of two values that stand in one place, as the elements of a list do: a literal number takes the type of
the other. -/
def joinedType : Option Ty → Option Ty → Except CheckError (Option Ty)
  | none, none => pure none
  | none, some t | some t, none => if t.isNum || t == .bool then pure (some t) else throw (.typeMismatch t .int)
  | some t, some u => if t == u then pure (some t) else throw (.typeMismatch t u)

/-- A form of what an index calls: its name, its parameters, each with what a call sees of it, the type of its result, and
whether it changes its receiver. -/
structure IndexForm where
  name : Name
  params : List (Param × Formal)
  result : Ty
  changes : Bool := false

/-- What a call of the declaration `fd` sees, which the program keeps under `key`. A `bound` one is a method called on a
value, its receiver. -/
def declaredForm (prog : Program) (key : Name) (fd : FunDecl) (bound : Bool := false) : IndexForm :=
  let ps := (fd.params.filter (·.conv != .out)).zip
    (formals ((prog.markers.lookup key).getD {}) ((prog.defaults.lookup key).getD []) fd.params)
  ⟨fd.name, if bound then ps.drop 1 else ps, (funSig fd false).result, bound && fd.params.head?.any (·.conv == .mutable)⟩

/-- The error of a call of `c` with the arguments `args`: they do not fill the parameters (`bindArgs`), or one has
another type than its parameter, or it may not be changed and the parameter is `mut`. -/
def IndexForm.misfit (c : IndexForm) (args : List IndexValue) : Option CheckError :=
  let names := args.map fun a => if a.keyword == "" then none else some a.keyword
  let ps := spreadKeywords names (spreadFormals names c.params)
  match bindArgs (ps.map (·.2)) names with
  | .error why => some why.error
  | .ok filled => (ps.zip filled).findSome? fun ((p, _), i) => do
    let a ← i.bind (args[·]?)
    if !fitsType a.ty p.ty then some (.typeMismatch p.ty (a.ty.getD .int))
    else if p.conv == .mutable && !a.can then some (.immutablePlace (.var p.name)) else none

/-- The first of `cs` that the arguments `args` fit. The error of the only one is its own, and
`many` that of several. `fixed` is the error of a call that changes a receiver that may not be changed. -/
def calledForm (cs : List IndexForm) (args : List IndexValue) (many : CheckError)
    (fixed : Option CheckError := none) : Except CheckError IndexForm :=
  let misfit (c : IndexForm) := (c.misfit args).or (if c.changes then fixed else none)
  match cs.find? (misfit · |>.isNone), cs with
  | some c, _ => pure c
  | none, [c] => throw ((misfit c).getD many)
  | none, _ => throw many

/-- The type of the call of the one of `cs` that the arguments `args` fit (`calledForm`). -/
def calledType (cs : List IndexForm) (args : List IndexValue) (many : CheckError)
    (fixed : Option CheckError := none) : Except CheckError (Option Ty) :=
  do pure (some (← calledForm cs args many fixed).result)

/-- The forms of the method `m` of a value of type `t`: those that a struct declares, or those of the library. -/
def methodForms (prog : Program) (t : Ty) (m : Name) : List IndexForm :=
  match t with
  | .struct s =>
    let (ms, statics) := ((findStruct prog s).map fun sd => (sd.methods, sd.statics)).getD ([], [])
    (ms.filter (baseName ·.name == m)).map fun fd =>
      declaredForm prog (heldStruct s ++ "." ++ fd.name) fd (!statics.contains fd.name)
  | _ =>
    let forms := if (libraryMethod t m).isEmpty then [[]] else libraryMethod t m
    forms.filterMap fun fs =>
      let sig := if t == .string then stringSig ("$String$" ++ m) else (methodSig prog t m fs.length).toOption
      sig.map fun sig =>
        let (self, ps) := if t == .string then (sig.params.head?, sig.params.tail) else (sig.self, sig.params)
        ⟨m, ps.zip (if fs.length == ps.length then fs else ps.map fun p => ⟨p.name, .regular, none⟩), sig.result,
          self.any (·.conv == .mutable)⟩

/-- The type of a call of the method `m` of a value of type `t`, where `can` tells whether the value may be
changed. -/
def methodType (prog : Program) (t : Ty) (m : Name) (args : List IndexValue) (can : Bool := false) :
    Except CheckError (Option Ty) :=
  match methodForms prog t m with
  | [] => throw (if (fieldOf prog t m).toOption.isSome then .missingMethod t "__call__" else .unknownAttribute (typeName t) m)
  | cs => calledType cs args (.noMatchingMethod m) (if can then none else some (.immutablePlace (.var "self")))

/-- The type of a call of the method `m` that names the struct `s`, `s.m(…)`. -/
def namedMethodType (prog : Program) (s m : Name) (args : List IndexValue) : Except CheckError (Option Ty) :=
  match (((findStruct prog s).map (·.methods)).getD []).filter (baseName ·.name == m) with
  | [] => throw (.unknownAttribute s m)
  | ms => calledType (ms.map fun fd => declaredForm prog (s ++ "." ++ fd.name) fd) args (.noMatchingMethod m)

end MojoGrimoire.Check
