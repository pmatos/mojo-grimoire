import MojoGrimoire.Check.Binding
import MojoGrimoire.Check.Overloads
import MojoGrimoire.Parse.CaseValues
import MojoGrimoire.Parse.Initializers
import MojoGrimoire.Parse.Unpacking

/-!
Braces with a name before one of the values that they hold, `{x=1, y=2}` (#1810).

They are a call of the type that is expected where they stand
(`tests/sweep/named-braces/README.md`). Inference tells which type that is, and
compile-time code then puts the call in their place
(`MojoGrimoire.Comptime.withMembers`). Where a function has several
declarations, the braces fit a parameter whose type has an initializer that
takes what they hold.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The name of the type that braces lack whose values have the names `names`,
none for one without a name: `{_,x=}`. -/
def bracesText (names : List (Option Name)) : Name :=
  "{" ++ ",".intercalate (names.map fun x? => x?.elim "_" (· ++ "=")) ++ "}"

/-- The names of the values in braces that have found no type, whose callee is
`f` (`bracesText`). -/
def bracesNames? (f : Name) : Option (List (Option Name)) :=
  match caseFault? f with
  | some (.type t) =>
    if !(t.startsWith "{") then none else if t == "{}" then some [] else
    some ((((t.drop 1).dropEnd 1).toString.splitOn ",").map fun x => if x == "_" then none else some (x.dropEnd 1).toString)
  | _ => none

/-- Whether inference made `e` from braces with names of which no type was
expected. -/
def isUntypedBraces : Expr → Bool
  | .call f _ => (bracesNames? f).isSome
  | _ => false

/-- A member `.c` in braces with names of which no type is expected: it fits the parameter of any
initializer, and is no error before that of the braces. -/
def openMember : Expr := .call (CaseFault.type "_").callee []

/-- What braces with names before some of the values `values` that they hold are,
where the type `exp` is expected (`namedBraces`). A number among the values, the
last of `asked` ones, asks which type that is (`memberQuestion`): the braces are a
call of it. With no such type they are no value, once what they hold is read, a member of the
type expected there aside; `None` is made by no call. -/
def bracesWithNames (exp : Ty) (asked : Bool) (values : List Expr) : Expr × Option Ty :=
  match exp, asked, values.getLast? with
  | .noneType, _, _ => (.call (noMatchName noneCall) ((if asked then values.dropLast else values).map (splitKeyword · |>.2)), none)
  | .unknown, _, _ | _, false, _ | _, _, none =>
    let (names, values) := ((if asked then values.dropLast else values).map splitKeyword).unzip
    (.call (CaseFault.type (bracesText names)).callee (values.map fun e => if startsExpected e then openMember else e), none)
  | t, true, some i => (.call memberQuestion [i, .list t []], some t)

/-- The parameters of each initializer of the type `t`, a struct, with what a call
sees of them. -/
def initFormals (prog : Program) (t : Ty) : List (List (Param × Formal)) :=
  (match t with | .struct s => findStruct prog s | _ => none).elim [] fun sd => (initCandidates prog sd).zipIdx.map fun ((c : Candidate), i) =>
    let key := overloadName (sd.name ++ ".__init__") i
    let declared := i < sd.earlierInits.length + sd.init.toList.length
    let marks := if declared then (prog.markers.lookup key).getD {} else {}
    let own : Param := ⟨.out, "self", t⟩
    c.fd.params.zip (formals marks (if declared then (prog.defaults.lookup key).getD [] else []) (own :: c.fd.params))

/-- Whether a number, a vector or an `Error`, the type `t`, is made of the values of braces with no names, one for each
lane, of which `fits` tells whether each converts to a type (#1917). A number with one value or none is one of
`madeOfValues`. -/
def madeOfLanes (prog : Program) (fits : List (Param → Bool)) (t : Ty) : Bool :=
  let takes (u : Ty) := fits.all (· ⟨.read, "value", u⟩)
  match t.lanes?, t with
  | some v, _ => if v.lane != .bool then takes (.num v.lane) else
    -- A literal of a number is any number, and also a `Bool` here.
    fits.all fun f => [[Ty.bool], [.num (.float .float32), .num (.float .float64)]].any (·.all fun u => f ⟨.read, "value", u⟩)
  | none, .num _ => fits.length > 1 && takes t
  | none, _ => t == errorTy prog

/-- Whether a value of the type `t` of the library is made of the values of braces with no names, of which `fits`
tells whether each converts to a type: a set of its elements, a number or a truth of one value or none, a text of
any, an empty list or dictionary, and an optional value of one value or none. -/
def madeOfValues (prog : Program) (fits : List (Param → Bool)) (t : Ty) : Bool :=
  let takes (u : Ty) := fits.all (· ⟨.read, "value", u⟩)
  if let some u := heldTy? prog t then fits.isEmpty || fits.length == 1 && takes u else
  match t with
  | .num _ | .bool => fits.isEmpty || fits.length == 1 && (takes t || [Ty.int, .bool, .num (.float .float64)].any takes)
  | .string => true
  | .list _ => fits.isEmpty
  | .struct s => match genericOf? s, (findStruct prog s).bind (·.fields.lookup entriesField) with
    | some "Set", some (.list u) => takes u
    | some "Dict", _ => fits.isEmpty
    | _, _ => false
  | _ => false

/-- Whether the parameter takes the argument `e` of a call: braces with names, or whose type no one knows yet, when an
initializer of its type takes each value that they hold, and any other
value as `known` tells. Every type that takes the braces takes them equally well. -/
def takesValue (prog : Program) (known : Expr → ResArg) : Expr → Param → Bool
  | e@(.call f es) =>
    let fits := es.attach.map fun ⟨e, _⟩ => takesValue prog known e
    match bracesNames? f with
    | none => if e == openMember then fun _ => true else fun p => (argConversions (known e) p).isSome
    | some names => fun p => names.all (·.isNone) && (madeOfValues prog fits p.ty || madeOfLanes prog fits p.ty) || (initFormals prog p.ty).any fun ps =>
      match bindArgs (ps.map (·.2)) names with
      | .error _ => false
      | .ok filled => (ps.zip filled).all fun ((q, _), i) => (i.bind (fits[·]?)).elim true (· q)
  | e => fun p => (argConversions (known e) p).isSome

end MojoGrimoire.Parse
