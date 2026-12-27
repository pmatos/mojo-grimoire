import MojoGrimoire.Parse.ClosureEnds
import MojoGrimoire.Parse.DictKeys
import MojoGrimoire.Parse.EntryNeeds
import MojoGrimoire.Parse.Functions
import MojoGrimoire.Parse.StructSlices
import MojoGrimoire.Parse.TakenEntries
import MojoGrimoire.Parse.TextIters
import MojoGrimoire.Parse.ViewParts
import MojoGrimoire.Check.WriteCalls

/-!
The calls that write to a writer (#2056).

A type that conforms to `Writer` has a method `write` for any number of
values that can be written, `w.write(a, b)`, and every such value has
`write_to` and `write_repr_to`, `x.write_to(w)`. A struct's own method of the
name comes first. Whatever the type of the writer, each is the one call that
writes to the place `w` (`MojoGrimoire.Check.writesText`). A call of the last two on a value of the library that
writes nothing is an error (`misfitWrite?`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether a value of the type `t` is a writer. -/
def isWriter (prog : Program) (t : Option Ty) : Bool := t.any (conformsTo prog · "Writer")

/-- The call of `callee` that writes the values `args` to the writer `w`. -/
def writesTo (w : Expr) (args : List Expr) (callee := stringWritePart) : Expr × Option Ty :=
  (.call callee ((w :: args).map borrowedTransfer), some .noneType)

/-- The call that writes to the writer `w` what `repr` gives for the value `e` of the
type `t`, if the model has it. -/
def reprWrite (prog : Program) (t : Ty) (e w : Expr) : Option Expr := do
  if t == .noneType then return (writesTo w [.str "None"]).1
  guard (printable prog t)
  let known := representable prog (prog.structs.length + 64) t
  return .call (if known then functionName reprWriter [closedText t] else unnamedRepr) [borrowedTransfer e, borrowedTransfer w]

/-- The call `x.m(args)` of `write_to` or `write_repr_to` on a value of the type `t` that
writes nothing, when `t` declares no method of the name: what it is given is no writer, or `t`
is a type of the library that holds what cannot be written, which is
`violatedConstraint`. The first of these is a call with the signature of the method. -/
def misfitWrite? (prog : Program) (t : Ty) (m : Name) (args : List (Expr × Option Ty)) : Option (Expr × Option Ty) := do
  let library := t matches .list _ | .array .. | .num _ | .bool | .string | .str _ | .listIter _ (.view _)
  let fits := match args with
    | [w] => isWriter prog w.2
    | _ => false
  guard (library || if fits then isOptionalTy t && (heldTy? prog t).any (!printable prog ·) else printable prog t)
  return (.call ((if fits then unmetMark else misfitMark) ++ m) (args.map fun r => borrowedTransfer r.1), some .noneType)

/-- The method call `p.m(args)` of a place of type `t`, with its arguments
inferred as `typed`, when it writes to a writer and the type declares no
method of its own for it. A call that `byRef` says to return a reference, as a writer,
is the place that this refers to. A method named without a call cannot be written. -/
def writingCall (prog : Program) (p : Place) (t : Option Ty) (m : Name)
    (typed : Thunk (List (Expr × Option Ty))) (byRef : Expr → Bool := fun _ => false) : Option (Expr × Option Ty) := do
  let hidden := hiddenWrite? m
  guard (hidden.isSome || ["write", "write_string", "write_to", "write_repr_to"].contains m)
  let any := t == some (.struct writerName)
  guard (any || (declaredMethod prog t m).isNone)
  let value := stringReceiver p
  let writer (e : Expr) : Expr := match e with
    | .method .. | .call .. => if byRef e then .place (.deref "$refWriter" e) else e
    | e => e
  let references := (typed.get.map (·.1)).filter isMethodRef
  -- A hole of a t-string is a value by itself; what `write` of a String is given fits one of its forms.
  if let (some _, e :: _) := (hidden, references) then return (.call "String" [e], none)
  if m == "write" && t == some .string && !references.isEmpty then
    return (.call (noMatchName stringWrite) [], none)
  if let some f := hidden then return writesTo (writer value) (typed.get.map (·.1)) f
  match m, typed.get with
  | "write", rs =>
    guard (isWriter prog t)
    return writesTo (writer value) (rs.map (·.1)) (if any then stringWriteAll else stringWrite)
  | "write_string", [r] =>
    guard (any || t == some .string)
    guard (textTy r.2 || viewsText r.2)
    return writesTo (writer value) [r.1]
  | "write_to", rs =>
    let written := match rs with
      | [w] => if isWriter prog w.2 && t.any (printable prog) then some (writesTo (writer w.1) [value]) else none
      | _ => none
    written <|> do misfitWrite? prog (← t) m rs
  | "write_repr_to", rs =>
    let written : Option Expr := match rs with
      | [w] => if isWriter prog w.2 then t.bind (reprWrite prog · value (writer w.1)) else none
      | _ => none
    (written.map (·, some .noneType)) <|> do misfitWrite? prog (← t) m rs
  | _, _ => none

/-- The method call `p.m(args)` of a place of type `t`, when it is the slice of a
struct (`TyEnv.structSlice`), writes to a writer (`writingCall`), makes a
dictionary from keys (`TyEnv.fromKeys?`), walks a dictionary (`TyEnv.entriesCall?`,
`TyEnv.takenEntries?`) or a text (`TyEnv.textIterator?`), gives the first element of a view
(`TyEnv.viewReference?`), or is a method of a dictionary or a set that destroys what cannot be destroyed (`unmetEntryCall?`), or a `deinit_with` that is given a closure (`TyEnv.closureEnd?`) or a
variable (`endedByValue?`). -/
def TyEnv.earlyCall (prog : Program) (env : TyEnv) (p : Place) (t : Option Ty) (m : Name)
    (typed : Thunk (List (Expr × Option Ty))) : Option (Expr × Option Ty) :=
  env.structSlice prog p t m typed <|> writingCall prog p t m typed (env.refResult prog) <|>
    env.fromKeys? prog p t m typed <|> env.entriesCall? prog p t m typed <|> env.takenEntries? prog p t m typed <|> env.textIterator? prog p t m typed <|>
    env.viewReference? prog p t m typed <|>
    (do unmetEntryCall? prog p (← t) m typed) <|> env.closureEnd? prog t p m typed <|> (do endedByValue? (← t) m typed)

end MojoGrimoire.Parse
