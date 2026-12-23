import MojoGrimoire.Core.Pattern
import MojoGrimoire.Core.Optional
import MojoGrimoire.Parse.Outside
import MojoGrimoire.Check.Env

/-!
The types with cases, `enum` and `union` (#1810).

Such a type is declared as a struct with fields that no program can name.
One says which case a value has, by its number, and each value that a case
of a `union` holds has a field of its own: a list of at most one element, as
an optional value has (`MojoGrimoire.Core.heldField`), which is empty when
the value has another case. So what a case holds is a place, as an element
of a list is, and dies with the value.

Each case is a static method that makes a value of it. An `enum` is copied
implicitly and compared by its case. A `union` can only be moved, unless it
declares a trait: it is then copied, compared or written by its case and
what that holds.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- A case of a type: its name, its number, and the types of the values that
it holds. -/
structure CaseShape where
  name : Name
  number : Nat
  held : List Ty

/-- The fields that hold the values of the case `c`, with their types. -/
def CaseShape.fields (c : CaseShape) : List (Name × Ty) := c.held.mapIdx fun i t => (caseField c.name i, t)

/-- The cases of the type `t` whose struct is `sd`, from the static methods
that make their values. -/
def caseShapes (t : CaseType) (sd : StructDecl) : List CaseShape :=
  t.cases.mapIdx fun k (c, _) =>
    let maker := sd.methods.find? fun fd => fd.name == c && isMakerBody fd.body
    ⟨c, k, maker.elim [] fun fd => fd.params.map (·.ty)⟩

/-- The place of the value in the field `f` of the value at `p`. -/
def heldAt (p : Place) (f : Name) : Place := .index (.field p f) (.int 0)

/-- Whether the value at `p` has the case numbered `k`. -/
def hasCase (p : Place) (k : Nat) : Expr := .binary .eq (.place (.field p tagField)) (.int k)

/-- The static method `fd` that makes a value of the case `c` of the struct
`sd`, whose fields are those of all the `cases`. -/
def makerDecl (sd : StructDecl) (cases : List CaseShape) (c : CaseShape) (fd : FunDecl) : FunDecl :=
  let held := cases.flatMap fun d => d.fields.mapIdx fun i (_, t) =>
    Expr.list (.list t) (if d.number == c.number then
      ((fd.params[i]?).map fun p => Expr.transfer (.var p.name)).toList else [])
  let make := overloadName sd.name (sd.earlierInits.length + 1)
  { fd with body := [.ret (some (.call make (.int c.number :: held)))] }

/-- The method that compares two values of the type named `s`: they are
equal when they have one case, and what it holds is equal. -/
def caseEquality (s : Name) (cases : List CaseShape) : FunDecl :=
  let compare (c : CaseShape) : Option Stmt :=
    let same := c.fields.map fun (f, _) =>
      Expr.binary .eq (.place (heldAt (.var "self") f)) (.place (heldAt (.var "other") f))
    match same with
    | [] => none
    | e :: es => some (.ifElse (hasCase (.var "self") c.number) [.ret (some (es.foldl (.binary .and) e))] [])
  let tag (x : Name) : Expr := .place (.field (.var x) tagField)
  ⟨"__eq__", [⟨.read, "self", .struct s⟩, ⟨.read, "other", .struct s⟩], .bool,
    .ifElse (.binary .ne (tag "self") (tag "other")) [.ret (some (.bool false))] [] ::
      cases.filterMap compare ++ [.ret (some (.bool true))], none, false⟩

/-- The opposite of `caseEquality`. -/
def caseInequality (s : Name) : FunDecl :=
  ⟨"__ne__", [⟨.read, "self", .struct s⟩, ⟨.read, "other", .struct s⟩], .bool,
    [.ret (some (.unary .not (.binary .eq (.place (.var "self")) (.place (.var "other")))))], none, false⟩

/-- The method that writes a value of the type named `s`: the type, the
case, and for a `union` what it holds in parentheses. -/
def caseWriter (s : Name) (union : Bool) (cases : List CaseShape) : FunDecl :=
  let write (e : Expr) := Stmt.expr (.method (.var "w") "write" [e])
  let text (c : CaseShape) : List Stmt :=
    let parts := c.fields.mapIdx fun i (f, _) =>
      (if i == 0 then [] else [write (.str ", ")]) ++ [write (.place (heldAt (.var "self") f))]
    write (.str (s ++ "." ++ c.name ++ if union then "(" else "")) :: parts.flatten ++
      if union then [write (.str ")")] else []
  ⟨"write_to", [⟨.read, "self", .struct s⟩, ⟨.mutable, "w", .string⟩], .noneType,
    cases.map (fun c => .ifElse (hasCase (.var "self") c.number) (text c) []) ++ [.pass], none, false⟩

/-- The initializer of a type that declares none, which only a value of the
type itself fits: a program makes its values by their cases. -/
def noInitDecl (s : Name) : FunDecl :=
  ⟨"__init__", [⟨.out, "self", .struct s⟩, ⟨.owned, "other", .struct s⟩], .noneType,
    [.assign (.var "self") (.transfer (.var "other"))], none, false⟩

/-- What is wrong with the declaration of the type `t`, whose struct is
`sd`, if anything is. -/
def caseTypeError (prog : Program) (t : CaseType) (sd : StructDecl) : Option CheckError :=
  let shapes := caseShapes t sd
  let bad (what : String) : Option CheckError := some (.unclassed what)
  let lacks (what : String) (can : Ty → Bool) : Option CheckError :=
    if shapes.any fun c => c.held.any (!can ·) then bad ("a case holds a value that is not " ++ what) else none
  let named := sd.methods.any fun fd => isMakerBody fd.body &&
    fd.params.zipIdx.any fun (p, i) => p.name != payloadName (i + 1)
  let clash := sd.methods.any fun fd => !isMakerBody fd.body && t.cases.any (·.1 == fd.name)
  if let some c := (t.cases.map (·.1)).find? fun c => (t.cases.countP (·.1 == c)) > 1 then some (.duplicate c)
  else if clash then bad "a case and a method of one name"
  else if named then bad "a value of a case with a name"
  else if t.cases.any (·.2 != t.union) then
    bad (if t.union then "a case of a union without parentheses" else "a case of an enum with parentheses")
  else if shapes.any (·.held.contains (.struct t.name)) then bad "a union that holds itself"
  else if !t.union then
    if !sd.fields.isEmpty then bad "a field of an enum"
    else if sd.deinit.isSome then some (.traitConformance sd.name "ImplicitlyCopyable")
    else if sd.copyInit.isSome then bad "an enum with a copy initializer"
    else none
  else (lacks "Deinitable" fun u => !(u matches .fn ..)) <|>
    if sd.copying == .none then none else lacks "Copyable" fun u => copyingOf prog u != .none

/-- The struct `sd` of the type with cases `t`, with the fields that hold
its values, and the methods that it has without declaring them. -/
def StructDecl.withCases (t : CaseType) (sd : StructDecl) : StructDecl :=
  let shapes := caseShapes t sd
  let has (tr : Name) : Bool := sd.conformances.contains tr
  let declares (m : Name) : Bool := sd.methods.any (·.name == m)
  let equality := if t.union && !has "Equatable" || declares "__eq__" then []
    else caseEquality sd.name shapes :: if declares "__ne__" then [] else [caseInequality sd.name]
  let writer := if has "Writable" && !declares "write_to" then [caseWriter sd.name t.union shapes] else []
  let makers := sd.methods.map fun fd =>
    match shapes.find? (·.name == fd.name) with
    | some c => if isMakerBody fd.body then makerDecl sd shapes c fd else fd
    | none => fd
  { sd with
    fields := (tagField, .int) :: shapes.flatMap fun c => c.fields.map fun (f, u) => (f, .list u)
    copying := if t.union then sd.copying else .implicit
    fieldwiseInit := true
    init := some (sd.init.getD (noInitDecl sd.name))
    methods := makers ++ equality ++ writer
    conformances := (sd.conformances ++ if t.union then [] else
      ["Copyable", "ImplicitlyCopyable", "Movable", "Equatable"]).eraseDups }

/-- The program `prog` with the struct of each of its types with cases
completed (`StructDecl.withCases`), and the declarations in their order. -/
def completeCases (prog : Program) : Program :=
  let shapeOf (sd : StructDecl) : Option CaseType := prog.cases.find? (·.name == sd.name)
  let structs := prog.structs.map fun sd => match shapeOf sd with
    | some t => StructDecl.withCases t sd
    | none => sd
  let order := prog.order.map fun
    | .struct i ms => .struct i (match prog.structs[i]?, structs[i]? with
      | some sd, some full => if (shapeOf sd).isNone then ms else
        (List.range full.fields.length).map .field ++ ms.filter (fun m => !(m matches .field _)) ++
          (if ms.contains .init then [] else [.init]) ++
          (List.range' sd.methods.length (full.methods.length - sd.methods.length)).map .method
      | _, _ => ms)
    | d => d
  { prog with structs, order }

/-- The first type with cases of the program that is not declared as one
can be (`caseTypeError`). -/
def casesError (prog : Program) : Option Rejection :=
  prog.cases.findSome? fun t => do
    let sd ← prog.structs.find? (·.name == t.name)
    pure ⟨t.name, ← caseTypeError prog t sd⟩

end MojoGrimoire.Parse
