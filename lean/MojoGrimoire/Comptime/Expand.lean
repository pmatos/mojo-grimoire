import MojoGrimoire.Comptime.EqualForOneType
import MojoGrimoire.Comptime.TraitClauses
import MojoGrimoire.Comptime.Hashers
import MojoGrimoire.Comptime.NamedMethods
import MojoGrimoire.Comptime.Symbolic
import MojoGrimoire.Comptime.ClaimedViews

/-!
The program without compile-time code that a program with it stands for, once
every declaration is valid for all values of its parameters
(`MojoGrimoire.Comptime.Symbolic`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The program `prog` with `ty` applied to the types that its functions and the
fields of its structs name. -/
def mapTypes (prog : Program) (ty : Ty → Ty) : Program :=
  let prog := mapFuns prog (FunDecl.mapIn ty id)
  { prog with structs := prog.structs.map fun sd => { sd with fields := sd.fields.map fun (f, t) => (f, ty t) } }

/-- The program with the prelude's type for the text of a string literal that is
known at compile time, as `expand` gives it. -/
def withStrings (prog : Program) : Program := mapTypes prog (Ty.substStructs [("StaticString", staticText)])

/-- The program `terms` as its errors of what each path does with its variables
are found: first those of the closures, the last one made first, then those
of the functions and the methods, then those of the plain functions inside
others. -/
def lateOrder (st : State) (terms : Program) : Program :=
  if st.headCopies.isEmpty then terms else
  let name (d : Decl) : Name := match d with
    | .func i => ((terms.funs[i]?).map (·.name)).getD ""
    | .struct i _ => ((terms.structs[i]?).map (·.name)).getD ""
  let rest := terms.order.filter fun d => !(st.headCopies ++ st.made ++ st.nestedFuns).contains (name d)
  { terms with
    funs := terms.funs.map fun fd => if st.headCopies.contains fd.name then { fd with body := stubBody } else fd
    order := st.made.filterMap (fun c => terms.order.find? (name · == c)) ++ rest ++
      st.nestedFuns.reverse.filterMap (fun g => terms.order.find? (name · == g)) ++
      terms.order.filter (st.headCopies.contains ∘ name) }

/-- The rejection that comes before `r`, the first one that `check` finds in the
program `terms`. A function named as a type, in brackets too, or as the target of an
assignment has its signature and its default values read first (#1595), whose code
of compile time the functions of which `isCheck` holds check. -/
def signatureFirst (isCheck : Name → Bool) (check : Program → Except Rejection Unit) (terms : Program) (r : Rejection) : Rejection :=
  let read (g : Name) : Rejection :=
    let isRead (d : Decl) : Bool := match d with
      | .func i => (terms.funs[i]?).any (·.name == g)
      | .struct .. => false
    if !terms.funs.any (·.name == g) then r else
    let alone := { terms with
      funs := terms.funs.map fun fd => if isCheck fd.name then fd else if fd.name == g then { fd with body := stubBody } else
        { fd with params := [], result := .noneType, body := stubBody }
      structs := terms.structs.map fun sd => if sd.name == r.decl then { sd with fields := [], init := none } else sd
      order := terms.order.filter isRead ++ terms.order.filter (!isRead ·) }
    match check alone with
    | .error first => if first.decl == g then first else r
    | .ok () => r
  match r.error with
  | .valueAsType g | .immutablePlace (.var g) | .typeMismatch (.struct "AnyType") (.struct g) => read g
  | _ => r

/-- The closure whose body, the declaration `d`, has an error at the variable
at `p` that it captures by `var`, a field of the closure, if one does. -/
def closureOf? (st : State) (d : Name) (p : Place) : Option Name :=
  if rootOf p == "self" then st.made.find? fun c => (methodCallee c "").isPrefixOf d else none

/-- What the rejection `r` means where the body of a closure changes a variable
that it captures by `var`: that is outside the subset (#937). -/
def closureError (st : State) (r : Rejection) : Stop :=
  match r.error with
  | .immutablePlace p =>
    if (closureOf? st r.decl p).isSome then .outside "a closure that changes a variable that it captures by `var`"
    else .rejected r
  | _ => .rejected r

/-- The program `terms` where the body of the closure `c` may move away what the
closure holds, as a method may move a part of a receiver that it changes, and
is then left without it. The body stands there as the function `c.body`. -/
def withMovable (st : State) (terms : Program) (c : Name) : State × Program :=
  let body := c ++ ".body"
  ({ st with headCopies := st.headCopies.erase body, made := st.made.map fun d => if d == c then body else d },
    { terms with
      funs := terms.funs.map fun fd => if fd.name != body then fd else
        { fd with params := fd.params.map fun p => if p.name == "self" then { p with conv := .mutable } else p }
      structs := terms.structs.map fun sd => if sd.name != c then sd else
        { sd with methods := sd.methods.map ({ · with body := stubBody }) } })

/-- Whether the struct `x` of the program is `Writable` and has parameters. A
field of it need not be `Writable` until the struct is written. -/
def writtenByFields (st : State) (x : Name) : Bool :=
  match st.structs.lookup x with
  | some (_, params) => !params.isEmpty && conformsTo st.out (.struct x) "Writable"
  | none => false

/-- The rejection `r` for a method that is not there, as that for its `where`
when it has one that does not hold. An initializer whose condition is false is no
initializer of the struct. -/
def lackingWhere (st : State) (r : Rejection) : Rejection :=
  let lacks (x : Name) (ms : List Name) : Rejection :=
    match st.missing.find? fun (y, m, _) => x == y && ms.contains m with
    | some (_, _, e) => { r with error := e }
    | none => r
  let unmade (x : Name) (m : Name) : Rejection :=
    let l := lacks x [m]
    if l.error matches .violatedConstraint .. then { r with error := .noMatchingInit (.struct x) } else l
  match r.error with
  | .missingMethod (.struct x) m | .unknownAttribute x m => lacks x [m]
  | .notCopyable (.struct x) => lacks x ["copy"]
  | .noMatchingInit (.struct x) => unmade x "copy"
  | .arityMismatch x _ n =>
    -- A method that a trait would give is one more that the call does not fit.
    let given (y m : Name) := ((st.structs.lookup y).bind fun (s, _) => findStruct st.source s).any fun sd =>
      (conditionsOf st.source sd).any fun (k, _) => (givenBy st.source k).contains m
    match st.missing.find? fun (y, m, _) => m == x && given y m && !st.source.funs.any (·.name == m) with
    | some (_, m, _) => { r with error := .noMatchingMethod m }
    | none => if n == 0 then unmade x "__init__" else r
  | .notAList (.struct x) => lacks x ["__getitem__", "__len__", "__setitem__"]
  | .notPrintable (.struct x) =>
    if writtenByFields st x then { r with error := .violatedConstraint (.struct "write_to") "where" } else r
  | _ => r

/-- The first error of the types of the declarations `terms`, as inference gives
them, and otherwise what is known of each path. A field that cannot be copied
comes before what the traits of a struct require. -/
def declarationTypes (st : State) (terms : Program) : Except Rejection (List Rejection) := do
  let field := st.late.find? (·.error matches .uncopyableField ..)
  let missing ← checkDecls terms false st.checks fun _ =>
    unless field.isSome do checkTraitRequirements { terms with structs := terms.structs.map (unconditional st) }
  if let some r := field then throw r
  pure missing

/-- The effect of a function that declares the effect `written` beside an `abi(…)` whose value
is the one that `a` names (`namedLevels`). -/
def computedEffect (written : Raising) (a : DecoratorArg) : Raising := if a matches .level "c" then .abiC else written

/-- The variable of the body `w` that `r` says is never given away (`refuseKept`). -/
def keptIn (w : Name) (r : Rejection) : Option Name := match r.error with
  | .missingExplicitDestruction x => if r.decl == w then some x else none
  | _ => none

/-- The program `source` with no body for the methods of complex numbers (#2507), whose text is valid for
all values of its parameters: checking it again would take most of the time of a small program. -/
def withSettledText (source : Program) : Program :=
  if !source.imported.any complexNames.contains then source else
  let settled (fd : FunDecl) : FunDecl := { fd with body := stubBody }
  { source with structs := source.structs.map fun sd => if sd.name != complexStruct source.imported then sd else
      { sd with init := sd.init.map settled, replacedInits := sd.replacedInits.map settled, methods := sd.methods.map settled } }

/-- What the pass that checks every declaration of the program `source` starts
with: each struct has the default methods of its traits (`withDefaults`), whose
bodies are checked where the traits stand. -/
def checkedState (source : Program) : State :=
  let source := withSettledText source
  { source := (withOpened (withDefaults source true)).indexed, checking := true
    declaredMethods := source.structs.map fun sd => (sd.name, sd.methods.length) }

/-- The first error of the declarations `terms`, as inference gives those that the pass made of the
program `source`, `prog`, when it left the state `st`: one of the types, or else one of what each path does
with its variables. -/
def checkMade (source : Program) (st : State) (prog terms : Program) : Except Stop Unit :=
  let checks (st : State) (terms : Program) : Except Rejection Unit := do
    let missing ← declarationTypes st terms
    -- A member that a trait declares again with another type comes last.
    let (held, late) := st.late.partition (·.error matches .missingExplicitDestruction _)
    let (again, late) := late.partition (·.error matches .duplicate _)
    if let some r := (late ++ clausedMethods source ++ openResults source ++ again).head? then throw r
    if let some e := st.moves.head? then throw e
    let defaults := source.defaults.map fun (key, ds) => (key, ds.map fun (_, e) => Stmt.expr e)
    let (reached, kept) := flowPart (lateOrder st terms) (st.unchosen ++ defaults)
    let ends := bodyEnds terms (Thunk.mk fun _ => edgedProgram terms)
    withLiteralMoves terms <| checkFlow reached false (missing.filter (kept ·.decl)) fun w =>
      if declares source ((dotParts w).headD "") then ends.abandonedAt w <|> held.findSome? (keptIn w) else none
    if (sourceBodies terms).any (assignsWithin ·.2) then checkSplitParts (Elab.elabProgram terms)
  let verdict (terms : Program) : Except Rejection Unit := match checks st terms with
    | .error r => match r.error with
      | .transferFromBorrowed p => match closureOf? st r.decl p with
        | some c =>
          let (st, terms) := withMovable st terms c
          match checks st terms with
          | .ok () => .error { r with error := .immutablePlace p }
          | e => e
        | none => .error r
      | _ => .error (signatureFirst (fun f => st.checks.turns.any (·.1 == f)) (fun p => (checks st p).mapError (unmarked st)) terms (unmarked st r))
    | .ok () => .ok ()
  let checked := verdict terms
  -- Only an error can be that of a method that the struct has, but nothing calls.
  let checked := match checked with
    | .error r => match withNamedMethods st prog r with
      | some prog => match verdict (inferRaw prog) with
        | .ok () => checked
        | e => e
      | none => checked
    | .ok () => checked
  checked.mapError fun r => closureError st (lackingWhere st (unmarked st r))

/-- The declarations `made` in the view `v`. -/
def viewedProgram (st : State) (made : Program) (v : ClaimedView) : Program :=
  withStrings (withConventions computedEffect (v.of st made))

/-- What inference makes of the program `prog`, as `inferRaw` gives it, and before it the same program with the
types of the library that it needs. -/
def inferredWith (prog : Program) : Program × Program :=
  let (needed, terms) := inferWithTuples (startingProgram prog)
  (needed, withGenericCopies (withNever terms))

/-- The structs of the library that the declarations `made` need, of those of the program `needed`
(`inferredWith`), and that no claim says anything about: nothing in their names can have another trait or
method in a view. They are the same in each view, so none has a body here: what these do was checked with
the whole program. -/
def settledStructs (st : State) (made needed : Program) : List StructDecl :=
  let claimed := ((made.structs.filter (·.archetype)).map (·.name) ++ st.widened.map (·.1) ++ st.waiting.map (·.1)).eraseDups
  let names := (claimed ++ claimed.map escapeHeld).eraseDups
  let settled := needed.structs.filter fun sd =>
    !made.structs.any (·.name == sd.name) && !names.any fun x => (sd.name.splitOn x).length > 1
  ({ read := some fun _ => false : ClaimedView }.of st { needed with structs := settled }).structs

/-- What inference makes of the program `prog` (`inferRaw`) with the structs `settled` as they are, which
have their markers in the program `whole`. -/
def inferBeside (settled : List StructDecl) (whole prog : Program) : Program :=
  if settled.isEmpty then inferRaw prog else
  let prog := startingProgram prog
  let structs := prog.structs.map fun sd => (settled.find? (·.name == sd.name)).getD sd
  let missing := settled.filter fun sd => !prog.structs.any (·.name == sd.name)
  let notes := whole.markers.filter fun (x, _) => missing.any (·.name == x) && (prog.markers.lookup x).isNone
  inferProgram { prog with structs := structs ++ missing, markers := prog.markers ++ notes }

/-- The first error of the types of the declarations `made`, which the pass that left the state
`st` made, in the view `v`. What a claim gives says nothing about what a path does with its variables,
but for the ends that `refuseClaimed` finds. What `settledStructs` gives is not made again. A type that
only a body names is not there without the body, so it is taken from `whole`, which has them all, and an
error counts if the program with every body and nothing from `whole` gives it too. -/
def viewedTypes (st : State) (made whole : Program) (settled : List StructDecl) (v : ClaimedView) : Except Rejection Unit :=
  let st := v.state st
  let found (terms : Program) : Except Rejection Unit := do
    let _ ← (declarationTypes st terms).mapError fun r => lackingWhere st (unmarked st r)
  if v.read.isNone && settled.isEmpty then found (inferRaw (viewedProgram st made v)) else
  let terms := inferBeside settled whole (viewedProgram st made v)
  let unread : ClaimedView := { read := some fun _ => false }
  let more := unread.of st { whole with structs := whole.structs.filter fun sd => (findStruct terms sd.name).isNone }
  let notes := whole.markers.filter fun (x, _) => (terms.markers.lookup x).isNone
  match found { terms with structs := terms.structs ++ more.structs, markers := terms.markers ++ notes }.indexed with
  | .error _ => found (inferRaw (viewedProgram st made { v with read := none }))
  | .ok () => .ok ()

/-- The first error of the program `source` that its declarations have, for
all values of their parameters (`checkMade`), with all that a claim gives somewhere, and then as
each part of the program sees the types (`claimedViews`). Otherwise what the pass found, such as
what is known of its conditions. `uncovered` finds a construct outside the subset. -/
def checkDeclared (uncovered : Program → Option String) (source : Program) : Except Stop State := do
  let start := checkedState source
  -- What a signature may use follows from the lookups in the bodies above it.
  let early := if source.extensions.all (·.traits.isEmpty) then [] else match (declared (reader readerFuel)).run start with
    | .ok (_, st) => st.early
    | .error _ => []
  let (made, st) ← (declared (reader readerFuel)).run { start with early }
  let prog := viewedProgram st made {}
  if let some what := uncovered prog then throw (.outside what)
  let (needed, whole) := inferredWith prog
  checkMade source st prog whole
  let settled := settledStructs st made needed
  for v in claimedViews st do
    let _ ← (viewedTypes st made whole settled v).mapError Stop.rejected
  pure st

/-- The first error of the types of the program `source` that its declarations
have, as `checkDeclared` finds it, but for a missing constant that a trait
promises, which comes after all of them. -/
def declaredTypeError (uncovered : Program → Option String) (source : Program) : Option Rejection :=
  match (declared (reader readerFuel)).run { checkedState (withEqualMarks (withNamedTraits (withLiteralTexts (withDefaultLambdas (numbered (withIteratorTrait source.withGiven)))))) with cut := true } with
  | .error _ => none
  | .ok (made, st) =>
    if (uncovered (viewedProgram st made {})).isSome then none else
    let (needed, whole) := inferredWith (viewedProgram st made {})
    let found (settled : List StructDecl) (v : ClaimedView) : Option Rejection := match viewedTypes st made whole settled v with
      | .error r => some r
      | .ok _ => none
    found [] {} <|> (claimedViews st).findSome? (found (settledStructs st made needed))

/-- Whether `x` is a variable or a parameter of the function `f` of the program `prog` that holds a number. -/
def holdsNumber (prog : Program) (f x : Name) : Bool :=
  let types (fd : FunDecl) : List (Name × Ty) := declaredTypes fd.body ++ fd.params.map fun p => (p.name, p.ty)
  let named := prog.funs.filter (·.name == f) ++ prog.structs.flatMap fun sd => sd.methods.filter (methodCallee sd.name ·.name == f)
  named.any fun fd => (types fd).lookup x matches some (.num _)

/-- The first index of the program `prog` that is known to lie outside its array, a tuple or a list, if
it has no other error. It is an error of the function that it stands in, as a failing
`comptime assert` is, so the function that is read first tells its own first (#1595). An index of a
number is none: only the run finds it. -/
def indexError? (prog : Program) : Option Rejection :=
  let prog := inferRaw (withStrings (withConventions computedEffect prog))
  match checkProgram prog with
  | .error r => match r.error with
    | .constantIndexOutOfBounds (.index p _) | .negativeIndex (.index p _) => match p with
      | .var x => if holdsNumber prog r.decl x then none else some r
      | _ => some r
    | _ => none
  | .ok () => none

/-- The program without compile-time code that runs as `source` does, where
`uncovered` finds a construct outside the subset. -/
def expand (uncovered : Program → Option String) (source : Program) : Except Stop Program := do
  let source := withEqualMarks (withNamedTraits (withLiteralTexts (withDefaultLambdas (numbered (withIteratorTrait source.withGiven)))))
  if setsLibraryFields source then throw (.outside "an initializer of an extension that sets the fields of a struct of the library")
  let found ← checkDeclared uncovered source
  let (prog, st) ← (reached (reader readerFuel) indexError?).run
    { source := { (withAnyWriters (withOpened (withHasherMethods (withDefaults (withLibraryWitnesses source) false)))) with copied := found.out.copied }.indexed, checking := false, decided := found.decided, viaTrait := found.viaTrait
      chosen := found.chosen, met := found.met, givers := found.givers, extended := found.extended }
  let prog := withStrings (withConventions computedEffect prog)
  if let some r := usedMark prog st.marks then throw (.rejected r)
  if let some what := uncovered prog then throw (.outside what)
  if prog.structs.any (writesNoName prog) then throw (.outside "a struct that writes its name with a parameter that has no text")
  pure prog

end MojoGrimoire.Comptime
