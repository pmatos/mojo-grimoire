import MojoGrimoire.Check.Printable
import MojoGrimoire.Parse.Library
import MojoGrimoire.Check.OwnedEnds
import MojoGrimoire.Parse.PointerOrigins

/-!
The single owner of a value (#1822), Mojo's `OwnedPointer`, from its text in the
language.

`OwnedPointer(v)` puts `v` in memory of its own, which ends with the owner. It
cannot be copied like a value, but `OwnedPointer(other=p)` owns a copy of what `p`
owns.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The owner of a value of the type `T`. -/
def singleOwnerSource : String := "
struct Owner:
    var _start: Pointer[T, MutUntrackedOrigin]

    def __init__(out self, *, unsafe_from_raw_pointer: Pointer[T, MutUntrackedOrigin]):
        self._start = unsafe_from_raw_pointer

    def __init__(out self, *, init_with: def() thin -> T):
        self._start = Pointer[T, MutUntrackedOrigin].unsafe_dangling()._new(1)
        self._start._write(init_with())

    def __init__(out self, var value: T):
        self._start = Pointer[T, MutUntrackedOrigin].unsafe_dangling()._new(1)
        self._start.unsafe_write(value^)

    def __deinit__(deinit self):
        self._start.unsafe_deinit_pointee()
        self._start._free()

    def __getitem__(ref self) -> ref[self] T:
        return self._start[]

    def ptr(ref self) -> Pointer[T, origin_of(self)]:
        return self._start._held()
"

/-- What an owner has whose value can move. -/
def endedSingleSource : String := "
struct Owner:
    def into_inner(deinit self) -> T:
        var r = self._start.unsafe_take_pointee()
        self._start._free()
        return r^

    def deinit_with(deinit self, f: def(var T) thin -> None):
        f(self._start._take())
        self._start._free()

    def _deinitRead(deinit self, f: def(T) thin -> None):
        f(self._start._take())
        self._start._free()
"

/-- What an owner has whose value can be copied. -/
def copiedOwnerSource : String := "
struct Owner:
    def _copied(self) -> Owner:
        var start = Pointer[T, MutUntrackedOrigin].unsafe_dangling()._new(1)
        start._write(self._start[].copy())
        return Owner(unsafe_from_raw_pointer=start)
"

/-- What an owner has whose value can be written. -/
def writtenSingleSource : String := "
struct Owner:
    def write_to(self, mut writer: Some[Writer]):
        writer._writeOne(self[])
"

/-- The struct of the owners of a value of the type `t`, named `s`. -/
def singleOwnerDecl (prog : Program) (s : Name) (t : Ty) : Option StructDecl := do
  let read := fromSource [("T", t), ("Owner", .struct s), ("Self", .struct s)] []
  let copies := copyingOf prog t != .none
  let writes := heldPrintable prog t
  let moves := !lacksBound prog t "Movable"
  let sd ← joined ((read singleOwnerSource).toList ++ (if moves then (read endedSingleSource).toList else []) ++
    (if copies then (read copiedOwnerSource).toList else []) ++
    (if writes then (read writtenSingleSource).toList else []))
  pure { sd with
    methods := sd.methods.map (FunDecl.origins prog)
    deinit := heldDeinit prog t sd.deinit
    conformances := ["Movable", heldEnd prog t, "RegisterPassable"] ++ if writes then ["Writable"] else [] }

end MojoGrimoire.Parse
