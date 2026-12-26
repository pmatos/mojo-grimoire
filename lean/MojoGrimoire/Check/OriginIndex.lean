import MojoGrimoire.Check.IndexCalls
import MojoGrimoire.Core.IntegerOps
import MojoGrimoire.Core.TextView

/-!
The type of the index in a written origin, `origin_of(xs[q.at(i) + 1])` (#1822).

The index is checked as any expression in that place is, and never runs. So a call of a function that may raise is no
error there, and a tuple may be subscripted past its end. What an expression may not change it may not change here
either: a parameter `ref xs` has no `xs.pop()`.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The type of a slice as the argument of a call. -/
def sliceTy : Ty := .struct "Slice"

/-- The method that the subscript with the values `vs` calls on a value of the struct type `t`. -/
def getterForm (prog : Program) (t : Ty) (vs : List IndexValue) : Except CheckError IndexForm :=
  match methodForms prog t "__getitem__" with
  | [] => throw (.notAList t)
  | cs => calledForm cs vs (.noMatchingMethod "__getitem__")

/-- The binary operators of an index by their text. -/
def indexOperators : List (String × BinOp) :=
  [("+", .add), ("-", .sub), ("*", .mul), ("@", .matMul), ("//", .floorDiv), ("%", .mod), ("/", .div), ("**", .pow),
   ("&", .bitAnd), ("|", .bitOr), ("^", .bitXor), ("<<", .shiftLeft), (">>", .shiftRight),
   ("<", .lt), ("<=", .le), (">", .gt), (">=", .ge), ("==", .eq), ("!=", .ne)]

/-- What the index `e` gives, a number or a truth value, when operators, conditions and `Int` make it of literals. -/
def _root_.MojoGrimoire.Core.IndexExpr.constant? : IndexExpr → Option (Int ⊕ Bool)
  | .number n => n.toInt?.map .inl
  | .truth b => some (.inr b)
  | .unary "+" e => e.constant?
  | .unary op e => do
    match op, ← e.constant? with
    | "not", v => some (.inr (!holds v))
    | "-", .inl n => some (.inl (-n))
    | "~", .inl n => some (.inl (-n - 1))
    | _, _ => none
  | .binary op a b => do
    let .inl x ← a.constant? | none
    let .inl y ← b.constant? | none
    let o ← indexOperators.lookup op
    match o.intOp? with
    | some o => if let .value n := o.evalLiteral x y literalBits then some (.inl n) else none
    | none => match o with
      | .lt => some (.inr (x < y))
      | .le => some (.inr (x ≤ y))
      | .gt => some (.inr (x > y))
      | .ge => some (.inr (x ≥ y))
      | .eq => some (.inr (x == y))
      | .ne => some (.inr (x != y))
      | _ => none
  | .choice a t b => do if holds (← t.constant?) then a.constant? else b.constant?
  | .call "Int" (.arg "" e .none) => do
    let .inl n ← e.constant? | none
    some (.inl n)
  | _ => none
where
  /-- Whether the constant `v` is true in a condition. -/
  holds (v : Int ⊕ Bool) : Bool := v.elim (· != 0) id

/-- Whether the index `e` is a call that may raise: of `Int` with a text, or of a function of the program. -/
def _root_.MojoGrimoire.Core.IndexExpr.mayRaise (prog : Program) : IndexExpr → Bool
  | .call "Int" (.arg _ .text _) => true
  | .call f _ => (findFun prog f).any fun fd => !(fd.raises matches .none)
  | _ => false

/-- Whether the keyword `k` names no parameter of the subscript of a list or a tuple but its only one, or is none. -/
def indexKeyword (k : Name) : Bool := k == "" || k == "idx"

/-- The number of the element of a tuple that the subscript `i` with the values `vs` leads to: one value, known before
the program runs. One that is no number, or that a function makes, is of no element that a pointer has. A call that may
raise has its own error there. -/
def tupleNumber (prog : Program) (i : IndexExpr) (vs : List IndexValue) : Except CheckError Int :=
  let i := match i with | .arg _ i .none => i | i => i
  if !(vs matches [_] && vs.all (indexKeyword ·.keyword)) then throw (.arityMismatch "__getitem__" 1 vs.length)
  else match i.constant? with
    | some (.inl n) => pure n
    | _ => throw (if i.mayRaise prog then .raisingCall else if i.reads then .valueAsType "index" else .typeMismatch .int .unknown)

/-- Whether the subscript with the values `vs` names a part of a text, by its bytes or its characters. -/
def namesPart (vs : List IndexValue) : Bool :=
  vs matches [_] && vs.all fun v => ["byte", "codepoint"].contains v.keyword && (numeric v.ty || v.ty == some sliceTy)

/-- Whether `vs` is one number. -/
def oneNumber (vs : List IndexValue) : Bool := vs matches [_] && vs.all fun v => numeric v.ty && indexKeyword v.keyword

/-- The error of the subscript of a text with the values `vs`, which names no part of it (`namesPart`): that of a number
and that of a slice are their own. -/
def textError : List IndexValue → CheckError
  | [{ ty, keyword := "", .. }] =>
    if numeric ty then .ambiguousStringIndex else if ty == some sliceTy then .ambiguousStringSlice
    else .noMatchingMethod "__getitem__"
  | _ => .noMatchingMethod "__getitem__"

/-- The type of an element of a value of type `t` that the subscript `i` with the values `vs` leads to. A struct is asked
by its method. -/
def elementType (prog : Program) (t : Option Ty) (i : IndexExpr) (vs : List IndexValue) : Except CheckError (Option Ty) :=
  match t with
  | none => pure none
  | some .string => if namesPart vs then pure (some textSpan) else throw (textError vs)
  | some t@(.struct _) => do
    if isTupleTy t then return some (← fieldOf prog t (toString (← tupleNumber prog i vs)))
    pure (some (← getterForm prog t vs).result)
  | some t => do
    let u ← countedElem t
    if vs matches [{ ty := some (.struct "Slice"), keyword := "", .. }] then pure (some (.array u 0))
    else if oneNumber vs then pure (if u == .unknown then none else some u) else throw (.noMatchingMethod "__getitem__")

/-- The type of the operator `op` on values of the types `a` and `b`: a method of the left one, or, when that is a
number that has none for the right one, the reflected method of the right one. -/
def operatorType (prog : Program) (op : BinOp) (a b : Option Ty) : Except CheckError (Option Ty) :=
  let m := binaryMethod op
  let reflected (e : CheckError) := match b with
    | some u@(.struct _) => if (methodForms prog u (reflectedMethod op)).isEmpty then throw e
      else methodType prog u (reflectedMethod op) [{ ty := a }]
    | _ => throw e
  match a, b with
  | none, none => pure (if compares op then some .bool else none)
  | none, some (.array .unknown _) => throw (.noMatchingMethod m)
  | none, some u => if u.isNum then pure (some (if compares op then .bool else u)) else reflected (.noMatchingMethod m)
  | some t@(.num _), b =>
    if op == .matMul then throw (.missingMethod t m) else
    if b.all (· == t) || op == .pow && numeric b then pure (some (if compares op then .bool else t))
    else reflected (if op == .pow then .noMatchingMethod m else .typeMismatch t (b.getD .int))
  | some .bool, b =>
    if !(compares op || op.isBitwise) then throw (.missingMethod .bool m)
    else if b == some .bool then pure (some .bool) else throw (.typeMismatch .bool (b.getD .int))
  | some t@(.list _), b =>
    if op != .add && op != .eq && op != .ne then throw (.missingMethod t m)
    else if b != some t && !(op != .add && t matches .list (.num _) && shownNumbers b) then throw (.typeMismatch t (b.getD .int))
    else if op == .add then throw (.implicitCopy t) else pure (some .bool)
  | some t, b =>
    if (methodForms prog t m).isEmpty then throw (.missingMethod t m) else methodType prog t m [{ ty := b }]

/-- The error of a value of type `t` where a condition is expected: a struct may lack `__bool__`. -/
def untested (prog : Program) (t : Option Ty) : Except CheckError Unit :=
  match t with
  | some t@(.struct _) => if (methodForms prog t "__bool__").isEmpty then throw (.missingMethod t "__bool__") else pure ()
  | _ => pure ()

/-- The type of a unary operator, `not`, `-`, `+` or `~`, on a value of type `t`. -/
def signedType (prog : Program) (op : String) (t : Option Ty) : Except CheckError (Option Ty) :=
  if op == "not" then do untested prog t; pure (some .bool) else
  let m := unaryMethod (if op == "-" then .neg else if op == "+" then .pos else .invert)
  match t with
  | none | some (.num _) => pure t
  | some .bool => if op == "~" then pure t else throw (.missingMethod .bool m)
  | some t => if (methodForms prog t m).isEmpty then throw (.missingMethod t m) else methodType prog t m []

/-- The type of a call of the library's function `f`, or of the type of numbers `f`, with arguments of the types
`ts`. -/
def libraryType (prog : Program) (f : Name) (ts : List (Option Ty)) : Except CheckError (Option Ty) :=
  let misfit : CheckError := .noMatchingInit .unknown
  let plain (t : Option Ty) := numeric t || t == some .bool || t == some .string || t.any isTextSpan
  -- A struct needs the trait, and not the method alone.
  let has (t : Option Ty) (trait : Name) := match t with
    | some (.struct s) => namesOneOf prog [trait] (prog.structs.length + 1) [s] ||
        ((dataStruct prog s).any fun sd => namesOneOf prog [trait] (prog.structs.length + 1) sd.conformances)
    | _ => false
  match f, ts with
  | "len", [some .string] => throw .ambiguousStringLength
  | "len", [t] => if numeric t || t matches some (.list _) | some (.array ..) | some (.listIter ..) || has t "Sized"
      then pure (some .int) else throw misfit
  | "abs", [t] => if numeric t then pure t else throw (.typeMismatch .unknown (t.getD .int))
  | "min", t :: ts | "max", t :: ts =>
    if (t :: ts).all numeric || (t :: ts).all (· == some .string) then
      match ts.foldlM joinedType t with
      | .ok t => pure t
      | .error _ => throw misfit
    else throw misfit
  | "String", [t] => if plain t || has t "Writable" then pure (some .string) else throw (.noMatchingInit .string)
  | "Bool", [t] => if plain t || has t "Boolable" then pure (some .bool) else throw (.noMatchingInit .bool)
  | "Int", [t, base] => if (numeric t || t == some .string) && numeric base then pure (some .int) else throw (.noMatchingInit .int)
  | _, ts => match NumTy.ofName? f with
    | some n =>
      let fits : Option Ty → Bool
        | some .string => Ty.num n == .int || n == .float .float64
        | t => plain t || f == "Int" && has t "Intable"
      if ts.length ≤ 1 && ts.all fits then pure (some (.num n)) else throw (.noMatchingInit (.num n))
    | none => throw misfit

/-- The type of a call of `f` with the arguments `args`: a function or a struct of the program, or a function of the
library. -/
def callType (prog : Program) (scope : IndexScope) (f : Name) (args : List IndexValue) :
    Except CheckError (Option Ty) :=
  let own := (prog.funs.filter (baseName ·.name == f)).map fun fd => declaredForm prog fd.name fd
  if let some (t, _) := scope f then throw (.missingMethod t "__call__")
  else if !own.isEmpty then calledType own args (.noMatchingInit .unknown)
  else match findStruct prog f with
    | some sd =>
      let inits := (sd.replacedInits ++ sd.init.toList).filter (baseName ·.name == "__init__")
      let cs := inits.map fun fd => { declaredForm prog (f ++ "." ++ fd.name) fd with result := .struct f }
      let fields : IndexForm := ⟨"__init__", sd.fields.map fun (x, t) => (⟨.owned, x, t⟩, ⟨x, .regular, none⟩), .struct f, false⟩
      -- A construction that does not fit has this error, however many initializers there are.
      let misfit := .noMatchingInit (.struct f)
      (calledType (if sd.fieldwiseInit then fields :: cs else cs) args misfit).mapError fun _ => misfit
    | none =>
      if preludeNames.contains f || (NumTy.ofName? f).isSome then
        -- The base of the number in a text is given by its name.
        if f == "Int" && args matches [{ ty := some .string, .. }, { keyword := "", .. }] then throw (.noMatchingInit .int)
        else libraryType prog f (args.map (·.ty))
      else throw (.unknownVariable f)

/-- The values of the index `e`: one, or for the arguments of a call, the bounds of a slice and the elements of a list
each of them. -/
def _root_.MojoGrimoire.Core.IndexExpr.values (prog : Program) (scope : IndexScope) :
    IndexExpr → Except CheckError (List IndexValue)
  | .number _ | .var "" => pure [{ ty := none }]
  | .text => pure [{ ty := some .string }]
  | .truth _ => pure [{ ty := some .bool }]
  | .none => pure []
  | .arg k e rest => do pure ({ ← first (e.values prog scope) with keyword := k } :: (← rest.values prog scope))
  | .var x => match scope x with
    | some (t, can) => pure [{ ty := some t, can }]
    | none =>
      if (prog.funs.filter (baseName ·.name == x)).length > 1 then throw (.ambiguousCall x)
      else if namesNoPlace prog x then pure [noIndexValue] else throw (.unknownVariable x)
  | .field e f => do
    let v ← first (e.values prog scope)
    let some t := v.ty | throw (.unknownAttribute "Int" f)
    match fieldOf prog t f with
    | .ok u => pure [{ ty := some u, can := v.can }]
    | .error err => if (methodForms prog t f).isEmpty then throw err else pure [noIndexValue]
  | .element (.tuple items) i => do
    let vs ← items.values prog scope
    pure [counted vs (← tupleNumber prog i (← i.values prog scope))]
  | .element e i => do
    let v ← first (e.values prog scope)
    let is ← i.values prog scope
    -- A slice of literals alone is one of them.
    if v.ty.isNone && i matches .span _ then return [v]
    pure [{ ty := ← elementType prog v.ty i is, can := v.can }]
  | .span bounds => do
    unless (← bounds.values prog scope).all (numeric ·.ty) do throw (.noMatchingMethod "__getitem__")
    pure [{ ty := some sliceTy }]
  | .call f args => do pure [{ ty := ← callType prog scope f (← args.values prog scope) }]
  | .method e m args => do
    let named := match e with
      | .var s => if (scope s).isNone && (findStruct prog s).isSome then some s else none
      | _ => none
    if let some s := named then return [{ ty := ← namedMethodType prog s m (← args.values prog scope) }]
    let v ← first (e.values prog scope)
    let some t := v.ty | throw (.unknownAttribute "Int" m)
    pure [{ ty := ← methodType prog t m (← args.values prog scope) v.can }]
  | .unary op e => do pure [{ ty := ← signedType prog op (← first (e.values prog scope)).ty }]
  | .binary op a b => do
    let t := (← first (a.values prog scope)).ty
    let u := (← first (b.values prog scope)).ty
    if op == "is" then throw (.missingMethod (t.getD .int) "__is__")
    if op == "in" then return [{ ty := some .bool }]
    if op == "and" || op == "or" then
      untested prog t
      untested prog u
      return [{ ty := if numeric t && numeric u || t == u then (joinedType t u).toOption.getD (some .bool) else some .bool }]
    let some o := indexOperators.lookup op | throw (.missingMethod (t.getD .int) op)
    pure [{ ty := ← operatorType prog o t u }]
  | .choice a test b => do
    let v ← first (a.values prog scope)
    untested prog (← first (test.values prog scope)).ty
    pure [{ ty := ← joinedType v.ty (← first (b.values prog scope)).ty }]
  | .list items => do
    let vs ← items.values prog scope
    let t ← match vs with
      | [] => pure none
      | v :: vs => vs.foldlM (fun t v => joinedType t v.ty) v.ty
    pure [{ ty := some (.array (t.getD .unknown) vs.length) }]
  | .tuple items => do
    let _ ← items.values prog scope
    pure [noIndexValue]
where
  /-- The only value that `vs` gives. -/
  first (vs : Except CheckError (List IndexValue)) : Except CheckError IndexValue := do
    pure ((← vs).headD noIndexValue)
  /-- The value at the place `n` of a tuple of the values `vs`, a negative one from the end. One past the end may stand
  there. -/
  counted (vs : List IndexValue) (n : Int) : IndexValue :=
    let v := if n < 0 then vs.reverse[(-n).toNat - 1]? else vs[n.toNat]?
    { v.getD { ty := none } with keyword := "" }

/-- The error of the index `i` in an origin, `xs[i]`, where any number is expected. A list of numbers is such an index
too, as the library takes it for a number. A slice has no place. -/
def indexError (prog : Program) (scope : IndexScope) (i : IndexExpr) : Option CheckError :=
  match i.values prog scope with
  | .error e => some e
  | .ok vs =>
    let shown := i matches .list _ && vs matches [{ ty := some (.array (.num _) _), .. }]
    if i matches .span _ then some (.escapingReference "__getitem__")
    else if oneNumber vs || shown then none else some (.noMatchingMethod "__getitem__")

end MojoGrimoire.Check
