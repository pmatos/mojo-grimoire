import MojoGrimoire.Check.Printable
import MojoGrimoire.Check.StructResolution
import MojoGrimoire.Parse.HashTypes
import MojoGrimoire.Check.OwnedEnds

/-!
The shared owner of a value (#1822), Mojo's `ArcPointer`, from its text in the
language.

`ArcPointer(v)` puts `v` in memory of its own, beside the number of its owners.
A copy of an owner is one more owner of the same value. An owner that ends
takes one away, and the last one ends the value. The value can be changed
through every owner, also through one that is only read. The number of owners is
an atomic value, so owners in several threads can share one (#2069).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- What the owners of a value share: their number and the value. -/
def sharedCellSource : String := "
@fieldwise_init
struct Cell:
    var _count: UInt64
    var value: T
"

/-- What this has whose value can move out of it. -/
def openCellSource : String := "
struct Cell:
    def _open(deinit self) -> T:
        return self.value^
"

/-- A shared owner of a value of the type `T`. -/
def sharedOwnerSource : String := "
struct Owner:
    var _cell: Pointer[Cell, MutUntrackedOrigin]

    def __init__(out self, var value: T):
        self._cell = Pointer[Cell, MutUntrackedOrigin].unsafe_dangling()._new(1)
        self._cell._write(Cell(1, value^))

    def __init__(out self, *, copy: Self):
        self._cell = copy._cell
        Enter(0, 1, self._cell[]._count)
        self._cell[]._count += 1
        Leave(0, 2, self._cell[]._count)

    def __deinit__(deinit self):
        Enter(3, 1, self._cell[]._count)
        self._cell[]._count -= 1
        var left = self._cell[]._count
        Leave(3, 2, self._cell[]._count)
        if left == 0:
            self._cell.unsafe_deinit_pointee()
            self._cell._free()

    def __getitem__(ref self) -> ref[self, _shared] T:
        return self._cell[].value

    def count(self) -> UInt64:
        Enter(0, 1, self._cell[]._count)
        var owners = self._cell[]._count
        Leave(0, 0, self._cell[]._count)
        return owners

    def ptr(ref self) -> ImmPointer[T, origin_of(self)]:
        return Pointer(to=self[])

    def _is(self, other: Owner) -> Bool:
        return self._cell == other._cell
"

/-- What an owner has whose value can move: a program can end it with a function that
takes the value of the last owner (#2051). -/
def endedOwnerSource : String := "
struct Owner:
    def _last(self) -> Bool:
        Enter(3, 1, self._cell[]._count)
        self._cell[]._count -= 1
        var left = self._cell[]._count
        Leave(3, 2, self._cell[]._count)
        return left == 0

    def deinit_with(deinit self, f: def(var T) thin -> None):
        if self._last():
            f(self._cell._take()._open())
            self._cell._free()

    def _deinitRead(deinit self, f: def(T) thin -> None):
        if self._last():
            f(self._cell._take()._open())
            self._cell._free()
"

/-- What an owner has whose value can be compared. -/
def equalOwnerSource : String := "
struct Owner:
    def __eq__(self, other: Owner) -> Bool:
        return self[] == other[]

    def __ne__(self, other: Owner) -> Bool:
        return self[] != other[]
"

/-- What an owner has whose value has a hash, which is its own. -/
def hashedOwnerSource : String := "
struct Owner:
    def __hash__(self, mut hasher: Hasher):
        hasher._update(self[])
"

/-- What an owner has whose value can be written. -/
def writtenOwnerSource : String := "
struct Owner:
    def write_to(self, mut writer: Some[Writer]):
        writer._writeOne(self[])
"

/-- The struct of what the owners of a value of the type `t` share, named
`s`. -/
def sharedCellDecl (prog : Program) (s : Name) (t : Ty) : Option StructDecl := do
  let read := fromSource [("T", t), ("Cell", .struct s)] []
  let moves := !lacksBound prog t "Movable"
  let sd ← joined ((read sharedCellSource).toList ++ (if moves then (read openCellSource).toList else []))
  pure { sd with fieldwiseInit := moves, copying := copyingOf prog t,
                 conformances := [if moves then "Movable" else "not Movable", heldEnd prog t] }

/-- The struct of the shared owners of a value of the type `t`, named `s`. -/
def sharedOwnerDecl (prog : Program) (s : Name) (t : Ty) : Option StructDecl := do
  let read := fromSource [("T", t), ("Owner", .struct s), ("Self", .struct s), ("Hasher", .struct anyHasherName),
    ("Cell", .struct (appliedName sharedCell [Print.tyText t])),
    ("Enter", .struct (numberCallee "enter" (.int .uint64))), ("Leave", .struct (numberCallee "leave" (.int .uint64)))] []
  let equal := t != .noneType && equatable prog t
  let hashes := hashable prog t
  let writes := printable prog t
  let moves := !lacksBound prog t "Movable"
  let sd ← joined ((read sharedOwnerSource).toList ++ (if moves then (read endedOwnerSource).toList else []) ++
    (if equal then (read equalOwnerSource).toList else []) ++
    (if hashes then (read hashedOwnerSource).toList else []) ++ (if writes then (read writtenOwnerSource).toList else []))
  pure { sd with
    init := if moves then sd.init else none
    copying := .implicit
    deinit := heldDeinit prog t sd.deinit
    conformances := ["Movable", "Copyable", "ImplicitlyCopyable", heldEnd prog t, "RegisterPassable"] ++
      (if equal then ["Equatable"] else []) ++ (if hashes then ["Hashable"] else []) ++ (if writes then ["Writable"] else []) }

/-- The call `ArcPointer(x)`, `OwnedPointer(x)` or `MaybeUninit(x)` of the name that the program
imports: it holds a value of the type that `x` has on its own. `args` holds the
inferred arguments, and `passed` the arguments as parameters take them. A place whose
value is copied only by `.copy()` is copied into an `OwnedPointer`. -/
def sharedConversion (prog : Program) (f : Name) (args : Thunk (List (Expr × Option Ty)))
    (passed : List Param → List Expr) : Option (Expr × Option Ty) := do
  guard ([sharedOwner, singleOwner, maybeOwner].contains f && prog.imported.contains f)
  let [(e, u)] := args.get | return (.call (noMatchName f) (args.get.map (·.1)), none)
  let t ← materialized e u
  let owner := Ty.struct (appliedName f [Print.tyText t])
  let value := match e with
    | .place p => if f == singleOwner && copyingOf prog t == .explicit then [.copy p] else passed [⟨.owned, "value", t⟩]
    | _ => passed [⟨.owned, "value", t⟩]
  return (.call (typeName owner) value, some owner)

end MojoGrimoire.Parse
