import MojoGrimoire.Interp.Operand
import MojoGrimoire.Interp.OutputText
import MojoGrimoire.Interp.View
import MojoGrimoire.Check.WriteCalls
import MojoGrimoire.Core.TextPieces
import MojoGrimoire.Core.TextRepr

/-!
How a value writes itself to a writer (#1333, #2056).

A value gives a writer its text in pieces, each one call of `write_string`: a
struct as its own `write_to` says, a list or an array its brackets, its
elements and what stands between them, and any other value its text
(`Value.pieces`). A `String` appends each piece, and a writer that the program
declares runs its own `write_string`. The library has two more writers, that no
program can name: the line that `print` writes, which sends its text in parts when
it gets long, and the one that only counts how long a text is. They differ from a
`String` in one respect. A `String` that is given two values or more to write
writes them twice, first to count how much room they need, and so does one that a
function takes as a writer of any type, even for one value. What a list or an
array writes for its elements is not written twice again, for they are given to a
writer of another type.
-/

namespace MojoGrimoire.Interp

open MojoGrimoire.Core MojoGrimoire.Check

/-- The writers of the library: a `String`, one that only collects or counts
what it is given, and one that writes each piece to the output `d` at once. -/
inductive Sink where
  | text
  | buffer
  | output (d : Nat)
  deriving BEq

/-- The name of the struct of a writer that is no `String` (`Sink.buffer`). -/
def bufferName : Name := "$Buffer"

/-- The name of the struct of a writer that is an output (`Sink.output`). -/
def outputName : Name := "$Output"

/-- A writer of the kind that has been given nothing yet. -/
def Sink.start : Sink → Value
  | .text => .string ""
  | .buffer => .struct bufferName [("text", .string ""), ("open", .int 1)]
  | .output d => .struct outputName [("to", .int d)]

/-- The name of the struct of the line of a `print`. -/
def lineName : Name := "$Line"

/-- The most bytes that the line of a `print` holds before it sends them to its
output. -/
def lineBytes : Nat := 4096

/-- The line of a `print` to the descriptor `d` that holds `text`. -/
def lineWriter (d : Nat) (text : String) : Value :=
  .struct lineName [("text", .string text), ("to", .int d)]

/-- What a line for the descriptor `d` holds once it is given the piece `p`,
where it held `text`. If there is no room for `p` (`lineBytes`), it first sends what
it held, and `p` too if that alone is longer than the room. -/
def linePiece (d : Nat) (text p : String) : EvalM String := do
  if text.utf8ByteSize + p.utf8ByteSize ≤ lineBytes then return text ++ p
  if !text.isEmpty then writeText d text
  if p.utf8ByteSize ≤ lineBytes then return p
  writeText d p
  return ""

/-- Makes the writer at `w` one that is no `String`, for the elements of a list
that write to it. -/
def openWriter (w : Ref) : EvalM Unit := do
  match ← readRef w with
  | .string text => writeRef w (.struct bufferName [("text", .string text), ("open", .int 1)])
  | .struct s [f, ("open", .int n)] => if s == bufferName then writeRef w (.struct s [f, ("open", .int (n + 1))])
  | _ => pure ()

/-- Ends what `openWriter` began: a writer that was a `String` is one again. -/
def closeWriter (w : Ref) : EvalM Unit := do
  match ← readRef w with
  | .struct s [f, ("open", .int n)] =>
    if s == bufferName then writeRef w (if n == 1 then f.2 else .struct s [f, ("open", .int (n - 1))])
  | _ => pure ()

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

/-- Gives the writer at `w` the pieces `ps` of a text, in order. The line of a
`print` may send some of its text (`linePiece`). -/
def putPieces (call : GetterCall) (w : Ref) (ps : List String) : EvalM Unit := do
  let own (s : Name) : EvalM Unit :=
    ps.forM fun p => discard (call (pieceCall s) [.arg (.place w), .arg (.value (.string p))] [] [] [])
  match ← readRef w with
  | .string text => writeRef w (.string (text ++ String.join ps))
  | .struct s [(f, .string text), (g, .int n)] =>
    if s == bufferName then writeRef w (.struct s [(f, .string (text ++ String.join ps)), (g, .int n)])
    else if s == lineName then writeRef w (lineWriter n.toNat (← ps.foldlM (linePiece n.toNat) text))
    else own s
  | .struct s fs =>
    if let (true, [(_, .int d)]) := (s == outputName, fs) then writeText d.toNat (String.join ps) else own s
  | _ => stuck "a write to no writer"

/-- The pieces of the text of the value `v`, which holds no others. -/
def Value.pieces (v : Value) : List String :=
  match v with
  | .int _ | .intLit _ | .num _ => numberPieces v.show
  | v => [v.show]

/-- The pieces of what `repr` gives for the value `v`, a number, a truth value
or a text: a number after the name of its type, in parentheses. -/
def Value.reprPieces (v : Value) : List String :=
  let named (name : String) := name :: "(" :: numberPieces v.show ++ [")"]
  match v with
  | .int _ | .intLit _ => named "Int"
  | .num x => named (if x.ty == .bool then x.ty.simdName else x.ty.settled.name)
  | .string text => textReprPieces text
  | v => [v.show]

/-- Writes the value `v` to the writer at `w`: a struct by its writer, which
`call` runs (`writerCall`, #1333), a list or an array by its elements, between
brackets and separated by `, `, and any other value by its pieces. A pointer in a
list or a struct writes its address, and is outside the subset when it names a variable. -/
def writeValue (call : GetterCall) (w : Ref) : Value → EvalM Unit
  | .struct s fs => do
    let self ← alloc (.struct s fs)
    let _ ← call (writerCall s) [.arg (.place self), .arg (.place w)] [] [] []
    discard (take self)
  | .list vs _ => do
    openWriter w
    putPieces call w ["["]
    vs.toList.zipIdx.attach.forM fun ⟨(v, i), _⟩ => do
      if i > 0 then putPieces call w [", "]
      writeValue call w v
    putPieces call w ["]"]
    closeWriter w
  | .pointer (.address n) => putPieces call w [addressText n]
  | .pointer _ => throw (.outside "the text of a pointer")
  | v => putPieces call w v.pieces
decreasing_by
  simp only [Value.list.sizeOf_spec]
  have := Value.sizeOf_elem (List.fst_mem_of_mem_zipIdx ‹_›)
  simp only at this
  omega

/-- The descriptor of the open file at `w`, if one is there. -/
def fileAt (w : Ref) : EvalM (Option Nat) := do
  match ← readRef w with
  | .struct s [("$file", .int d)] => pure (if ["FileHandle", "FileHandle[]"].contains s then some d.toNat else none)
  | _ => pure none

/-- The text that `write` gives to a new writer of the kind `sink`, which keeps
none if it is an output. -/
def collected (sink : Sink) (write : Ref → EvalM Unit) : EvalM String := do
  let w ← alloc sink.start
  write w
  match ← take w with
  | .string text | .struct _ [(_, .string text), _] => pure text
  | .struct _ [(_, .int _)] => pure ""
  | _ => stuck "a writer that holds no text"

/-- Writes the values `vs` to the descriptor `d` through a line (`lineWriter`), and at
the end sends what it still holds. -/
def writeLine (call : GetterCall) (d : Nat) (vs : List Value) : EvalM Unit := do
  let w ← alloc (lineWriter d "")
  vs.forM (writeValue call w)
  match ← take w with
  | .struct _ [(_, .string text), _] => if !text.isEmpty then writeText d text
  | _ => stuck "a line that holds no text"

/-- The text that the value `v` writes to a writer of the kind `sink`. -/
def writtenText (call : GetterCall) (sink : Sink) (v : Value) : EvalM String := do
  match v, sink with
  | .struct .., _ | .list .., _ | .pointer _, _ | _, .output _ => collected sink fun w => writeValue call w v
  | v, _ => pure v.show

/-- The most bytes that a `String` holds in itself. A longer one has them in
memory of its own. -/
def heldBytes : Nat := 23

/-- Writes the values `vs` to a writer that only counts, and gives whether a
text of `size` bytes and theirs is longer than a `String` holds in itself
(`heldBytes`). -/
def countedLong (call : GetterCall) (size : Nat) (vs : List Value) : EvalM Bool := do
  let sizes ← vs.mapM fun v => do pure (← writtenText call .buffer v).utf8ByteSize
  pure (sizes.foldl (· + ·) size > heldBytes)

/-- Writes the values `vs`, one after the other, to the writer at `w`. A
`String` first counts them (`countedLong`), if they are `counted`: when they are
two or more, or when the call takes a writer of any type. One that gets too
long is given them through a writer that is no `String` (`openWriter`). An
open file is given the text of them all at once, which is lost if the file is
not open for writing (#1821). -/
def writeValues (call : GetterCall) (w : Ref) (vs : List Value) (counted : Bool) : EvalM Unit := do
  if let some d := ← fileAt w then
    return ← writeText d (String.join (← vs.mapM (writtenText call .buffer)))
  let .string text ← readRef w | vs.forM (writeValue call w)
  let long ← if counted then countedLong call text.utf8ByteSize vs else pure false
  if long then openWriter w
  vs.forM (writeValue call w)
  if long then closeWriter w

/-- Writes the value `v` to the writer at `w`, as `v.write_to(w)` does
(`writeValue`). A number with a point gives its text to `w.write` and any other
value to `w.write_string`, which an open file tells apart (`writeValues`). -/
def writePart (call : GetterCall) (w : Ref) (v : Value) : EvalM Unit := do
  if v matches .num (.float _) then writeValues call w [v] false else writeValue call w v

end MojoGrimoire.Interp
