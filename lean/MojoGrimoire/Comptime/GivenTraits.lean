import MojoGrimoire.Core.LibraryExtension
import MojoGrimoire.Comptime.MemberValues
import MojoGrimoire.Comptime.PrintedName

/-!
Where a struct conforms to a trait that an extension gives it (#2503).

The struct itself does not conform. In a body that sees the extension a bound accepts the struct, but only once the
heads of the extensions were checked, at the turn of the first one in the main file or because a
member of the struct was looked up (`tests/sweep/extensions-conform/README.md`). So the first pass reads
the bodies in the order in which the language checks them, and keeps the heads checked so far.
In the body of a generic function that a call runs the conformance holds.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- What the head of the extension `e` checks: nothing when its members and its traits are all right. -/
def headErrors (source : Program) (e : Extension) : List Stmt :=
  (((source.funs.find? (·.name == e.head)).map (·.body)).getD []).filter (· != .pass)

/-- The name by which an extension names the type `t`, if it is one of the library (`State.libraryName?`). A struct that the library
declares in Mojo has a copy for each choice of its parameters. -/
def State.libraryTarget? (st : State) (t : Ty) : Option Name :=
  let declared : Option Name := match t with
    | .struct s => (st.structs.lookup (heldStruct s)).map (·.1)
    | _ => none
  (declared.filter st.extended.contains).orElse fun _ => st.libraryName? t

/-- The name by which an extension names the type `t`. -/
def State.extendedName? (st : State) (t : Ty) : Option Name :=
  match t with
  | .struct s => if (findStruct st.out s).isSome || st.extended.isEmpty then some s else st.libraryName? t
  | t => if st.extended.isEmpty then none else st.libraryName? t

/-- Whether the extension `e` gives its struct the trait `k` in the body being read. -/
def State.gives (st : State) (e : Extension) (k : Name) : Bool :=
  (!st.checking || st.headed.contains e.number && st.source.sees st.place e) &&
    (givenBounds st.source e).contains k

/-- Whether a value of the type `t` meets the bound `k` in the body being read. -/
def State.meetsHere (st : State) (t : Ty) (k : Name) : Bool :=
  let own (k : Name) := meetsBound st.out t k st.withLibrary
  match st.extendedName? t with
  | some s => match st.givenTo s with
    | [] => own k
    | es => (namedTraits k).all fun k => (own k && !es.any (·.traits.contains k)) || es.any (st.gives · k)
  | none => own k

/-- Whether `conforms_to(t, k)` holds for a type that is no type parameter. Where the program writes the
type itself, a trait that an extension gives does not count, also when the code runs, which `viaTrait` tells. The
question stands in the constant `inside`, or else in the body being read. -/
def State.conformsIn (st : State) (t : Ty) (k inside : Name) : M Bool := do
  let own := meetsBound st.out t k st.withLibrary
  let some s := st.extendedName? t | return own
  let given := (st.givenTo s).any fun e => (givenBounds st.source e).contains k
  if !given then return own
  let site := if inside.startsWith constantKeyStart || st.source.constants.any (fun c => c.owner.isNone && c.name == inside) then inside else st.current
  let call := s!"{site} conforms_to({((st.structs.lookup s).map (·.1)).getD s}, {k})"
  if !st.checking then return (st.viaTrait.lookup call).isNone
  modify fun st => { st with viaTrait := (call, k) :: st.viaTrait }
  return false

/-- What notes that the call of the method `m` of `p` in the body `current` goes through a trait (`noteWitness`). -/
def witnessCall (current : String) (p : Place) (m : Name) : String := s!"{current} {Print.placeText p}.{m} witness"

/-- Notes that the extension whose head is the function `f` had its turn. -/
def noteTurn (f : Name) : M Unit := modify fun st =>
  if st.givers.isEmpty then st else
  { st with headed := st.headed ++ ((st.givers.filter (·.head == f)).map Extension.number) }

/-- Notes that a member of the type with the name `s` is looked up, which checks the heads of the extensions of it
that the body sees. What is wrong in one is then reported there. -/
def noteNamed (r : Reader) (sc : Scope) (s : Name) : M Unit := do
  let st ← get
  let new : List Extension := (st.givenTo s).filter fun e => st.source.sees st.place e && !st.headed.contains e.number
  unless new.isEmpty do
    let numbers := new.map Extension.number
    set { st with headed := st.headed ++ numbers, early := st.early ++ numbers.map (st.turn, ·) }
    for e in new do
      for s in ← r.block sc (headErrors st.source e) do addExtra s

@[inherit_doc noteNamed]
def noteLookup (r : Reader) (sc : Scope) (t : Option Ty) : M Unit := do
  if let some s := t.bind (← get).extendedName? then noteNamed r sc s

/-- The types of the fields of the struct `sd`, a declaration of the main file, when it has members that the language
makes: an initializer of all fields, or one that copies or moves. These look the types up. -/
def madeFrom (source : Program) (sd : StructDecl) : List Ty :=
  let isMade := sd.fieldwiseInit ||
    sd.copying != .none && sd.copyInit.isNone
  if fileOfName source.mark sd.name == 0 && isMade then sd.fields.map (·.2) else []

/-- Before the signature of the declaration `d` is read, or the head of the struct: the heads that were
checked above it, those of the main file at their turn, and those of the types of fields (`madeFrom`). -/
def headsAbove (d : Decl) : M Unit := modify fun st =>
  if st.givers.isEmpty && st.extended.isEmpty then st else
  let numberOf (f : Name) := st.source.funs.findIdx (·.name == f)
  let same : Decl → Decl → Bool
    | .func i, .func j | .struct i _, .struct j _ => i == j
    | _, _ => false
  let turnOf (d : Decl) := (st.source.order.findIdx? (same d)).getD 0
  let place := match d with
    | .func i => ((st.source.funs[i]?).map (·.name)).getD ""
    | .struct i _ => ((st.source.structs[i]?).map (·.name)).getD ""
  let turn := turnOf d
  let above := st.givers.filter fun (e : Extension) => e.number < 1000 && turnOf (.func (numberOf e.head)) < turn
  let held := (st.source.structs.zipIdx.map fun (sd, i) => (madeFrom st.source sd).filterMap st.extendedName? |>.flatMap st.givenTo
    |>.filter (st.source.sees sd.name) |>.map fun e => (2 * turnOf (.struct i []), e.number)).flatten
  let early := (st.early ++ held).eraseDups
  { st with place, turn := 2 * turn, early, headed := above.map (·.number) ++ (early.filter (·.1 < 2 * turn)).map (·.2) }

/-- Before the body of the declaration `d`, the one number `at_` of the text, is read. The members of a
struct of the main file come after all functions. -/
def bodyTurn (d : Decl) (at_ : Nat) : M Unit := modify fun st =>
  if st.givers.isEmpty then st else
  let turn := 2 * (if d matches .struct .. then membersTurn at_ else at_)
  { st with turn := turn + 1, headed := (st.headed ++ (st.early.filter (·.1 ≤ turn)).map (·.2)).eraseDups }

/-- The declarations `ds` in the order in which their bodies are checked, each with its number: the
members of structs come after all functions of their file. -/
def checkedOrder (source : Program) (givers : List Extension) (ds : List Decl) : List (Decl × Nat) :=
  let ds := ds.zipIdx
  if givers.isEmpty then ds else
  let nameOf : Decl → Name
    | .struct i _ => ((source.structs[i]?).map (·.name)).getD ""
    | .func i => ((source.funs[i]?).map (·.name)).getD ""
  let (main, rest) := ds.partition fun (d, _) => fileOfName source.mark (nameOf d) == 0
  let (structs, others) := main.partition fun (d, _) => d matches .struct ..
  others ++ structs ++ rest

/-- The declarations `ds`, which `starts` divides in parts, each with the number that its part has in the
text, in the order of the text. -/
def textOrder (givers : List Extension) (starts : List (Nat × Nat)) (ds : List Decl) : List Decl :=
  if givers.isEmpty then ds else
  let ends := (starts.drop 1).map (·.2) ++ [ds.length]
  let parts := (starts.zip ends).map fun ((n, a), b) => (n, (ds.take b).drop a)
  (parts.mergeSort fun p q => p.1 ≤ q.1).flatMap (·.2)

/-- Whether the method at `key` of the struct `s` with the signature `sig` is one of an extension that does not know
the condition of the struct, which is noted (`refuseUnproven`). It knows one that its own signature `own` repeats. -/
def besideCondition (s : Name) (sig own : CtSig) (key : Name) : M Bool := do
  let text (c : Expr) := (Print.exprText 0 c).replace "Self." ""
  let beside := ((← get).source.extensionOf key).isSome && sig.claims.any fun c => !own.claims.any (text · == text c)
  if !sig.claims.isEmpty then modify fun st => { st with unproven := if beside then s else "" }
  return beside

end MojoGrimoire.Comptime
