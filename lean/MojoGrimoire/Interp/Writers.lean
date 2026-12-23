import MojoGrimoire.Interp.Operand
import MojoGrimoire.Interp.View
import MojoGrimoire.Check.Printable
import MojoGrimoire.Core.TextPieces

/-!
How a value writes itself to a writer (#1333, #2056).

A value gives a writer its text in pieces, each one call of `write_string`: a
struct as its own `write_to` says, a list or an array its brackets, its
elements and what stands between them, and any other value its text
(`Value.pieces`). A `String` appends each piece, and a writer that the program
declares runs its own `write_string`. The library has two more writers, that no
program can name: the line that `print` writes, and the one that only counts
how long a text is. They differ from a `String` in one respect. A `String` that
is given two values or more to write writes them twice, first to count how much
room they need, and so does one that a function takes as a writer of any type,
even for one value.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- The writers of the library: a `String`, and one that only collects or counts
what it is given. -/
inductive Sink where
  | text
  | buffer
  deriving BEq

/-- The name of the struct of a writer that is no `String` (`Sink.buffer`). -/
def bufferName : Name := "$Buffer"

/-- A writer of the kind that has been given nothing yet. -/
def Sink.start : Sink → Value
  | .text => .string ""
  | .buffer => .struct bufferName [("text", .string "")]

/-- The function that runs the writer of a value of the struct `s`
(`Check.writeMethod`) on `self`, borrowed, and any writer `w`. -/
def writerCall (s : Name) : FunDecl :=
  ⟨Check.writeMethod, [⟨.read, "self", .struct s⟩, ⟨.mutable, "w", .struct writerName⟩], .noneType,
    [.expr (.call (methodCallee s Check.writeMethod) [.place (.var "self"), .place (.var "w")])],
    none, false⟩

/-- The function that gives the writer `w` of the struct `s` one piece of a
text. -/
def pieceCall (s : Name) : FunDecl :=
  ⟨"$piece", [⟨.mutable, "w", .struct s⟩, ⟨.read, "string", textSpan⟩], .noneType,
    [.expr (.call (methodCallee s "write_string") [.place (.var "w"), .place (.var "string")])], none, false⟩

/-- Gives the writer at `w` the pieces `ps` of a text, in order. -/
def putPieces (call : GetterCall) (w : Ref) (ps : List String) : EvalM Unit := do
  match ← readRef w with
  | .string text => writeRef w (.string (text ++ String.join ps))
  | .struct s [(f, .string text)] =>
    if s == bufferName then writeRef w (.struct s [(f, .string (text ++ String.join ps))])
    else ps.forM fun p => discard (call (pieceCall s) [.arg (.place w), .arg (.value (.string p))] [] [] [])
  | .struct s _ => ps.forM fun p => discard (call (pieceCall s) [.arg (.place w), .arg (.value (.string p))] [] [] [])
  | _ => stuck "a write to no writer"

/-- The pieces of the text of the value `v`, which holds no others. -/
def Value.pieces (v : Value) : List String :=
  match v with
  | .int _ | .intLit _ | .num _ => numberPieces v.show
  | v => [v.show]

/-- Writes the value `v` to the writer at `w`: a struct by its writer, which
`call` runs (`writerCall`, #1333), a list or an array by its elements, between
brackets and separated by `, `, and any other value by its pieces. -/
def writeValue (call : GetterCall) (w : Ref) : Value → EvalM Unit
  | .struct s fs => do
    let self ← alloc (.struct s fs)
    let _ ← call (writerCall s) [.arg (.place self), .arg (.place w)] [] [] []
    discard (take self)
  | .list vs _ => do
    putPieces call w ["["]
    vs.toList.zipIdx.attach.forM fun ⟨(v, i), _⟩ => do
      if i > 0 then putPieces call w [", "]
      writeValue call w v
    putPieces call w ["]"]
  | v => putPieces call w v.pieces
decreasing_by
  simp only [Value.list.sizeOf_spec]
  have := Value.sizeOf_elem (List.fst_mem_of_mem_zipIdx ‹_›)
  simp only at this
  omega

/-- The text that the value `v` writes to a writer of the kind `sink`. -/
def writtenText (call : GetterCall) (sink : Sink) (v : Value) : EvalM String := do
  match v with
  | .struct .. | .list .. =>
    let w ← alloc sink.start
    writeValue call w v
    match ← take w with
    | .string text | .struct _ [(_, .string text)] => pure text
    | _ => stuck "a writer that holds no text"
  | v => pure v.show

/-- Writes the values `vs`, one after the other, to the writer at `w`. A
`String` writes them twice, first to one that only counts, when they are two or
more, or when the call takes a writer of any type (`any`). -/
def writeValues (call : GetterCall) (w : Ref) (vs : List Value) (any : Bool) : EvalM Unit := do
  if (any || vs.length > 1) && ((← readRef w) matches .string _) then
    vs.forM fun v => discard (writtenText call .buffer v)
  vs.forM (writeValue call w)

end MojoGrimoire.Interp
