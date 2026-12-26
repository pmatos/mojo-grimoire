import MojoGrimoire.Core.TypeText
import MojoGrimoire.Parse.Library
import MojoGrimoire.Parse.PointerOrigins

/-!
Memory that a program manages itself (#1822), from its text in the language:
Mojo's `Layout`, `Allocation`, `alloc` and `dealloc`.

`alloc(Layout[T](length=n))` gives an `Allocation[T]`: `n` places for values of
the type `T`, with no value in them. The program writes and destroys the values
through pointers, and gives the memory back with `dealloc(a^)`, which destroys
no value in it, or leaves it to a pointer, `a^.unsafe_leak()`. A
`ThinAllocation[T]` is such memory without its size.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The type of a request for places for values of the type `t`. -/
def layoutTy (t : Ty) : Ty := .struct (appliedName layoutOwner [Print.tyText t])

/-- The type of memory with places for values of the type `t`. -/
def allocationTy (t : Ty) : Ty := .struct (appliedName allocationOwner [Print.tyText t])

/-- The type of such memory that does not hold its size. -/
def thinTy (t : Ty) : Ty := .struct (appliedName thinOwner [Print.tyText t])

/-- A request for places: how many. -/
def layoutSource : String := "
struct Layout:
    var _length: Int

    def __init__(out self, length: Int):
        self._length = length

    def __len__(self) -> Int:
        return self._length
"

/-- What writes a request, where the type of a value is written `HEAD`. -/
def writtenLayoutSource : String := "
struct Layout:
    def write_to(self, mut writer: Some[Writer]):
        var align = Start.unsafe_dangling()._align()
        writer._writeOne(\"Layout[HEAD, alignment=\")
        writer._writeOne(align)
        writer._writeOne(\"](length=\")
        writer._writeOne(self._length)
        writer._writeOne(\")\")
"

/-- Memory of the program's own. -/
def allocationSource : String := "
struct Memory:
    var _start: Pointer[T, MutUntrackedOrigin]
    var _layout: Layout

    def __init__(out self, start: Pointer[T, MutUntrackedOrigin], layout: Layout):
        self._start = start
        self._layout = layout

    def __len__(self) -> Int:
        return self._layout._length

    def layout(self) -> Layout:
        return self._layout

    def unsafe_ptr(ref self) -> Pointer[T, origin_of(self)]:
        return self._start._held()

    def unsafe_leak(deinit self) -> Pointer[T, MutUntrackedOrigin]:
        return self._start

    def into_thin(deinit self) -> Thin:
        return Thin(self._start)
"

/-- Memory of the program's own that does not know its size. -/
def thinSource : String := "
struct Thin:
    var _start: Pointer[T, MutUntrackedOrigin]

    def __init__(out self, start: Pointer[T, MutUntrackedOrigin]):
        self._start = start

    def unsafe_ptr(ref self) -> Pointer[T, origin_of(self)]:
        return self._start._held()

    def unsafe_leak(deinit self) -> Pointer[T, MutUntrackedOrigin]:
        return self._start

    def unsafe_with_layout(deinit self, layout: Layout) -> Memory:
        return Memory(self._start, layout)
"

/-- `alloc`, which gives the memory that `layout` asks for. -/
def allocSource : String := "
def F(layout: Layout) -> Memory:
    return Memory(Pointer[T, MutUntrackedOrigin].unsafe_dangling()._new(layout._length), layout)
"

/-- `dealloc`, which gives memory back. -/
def deallocSource : String := "
def F(var allocation: Memory):
    allocation^.unsafe_leak()._free()
"

/-- What the names in these texts stand for, for values of the type `t`. -/
def memoryNames (t : Ty) : List (Name × Ty) :=
  [("T", t), ("Layout", layoutTy t), ("Memory", allocationTy t), ("Thin", thinTy t)]

/-- The struct `Layout[T]` for the type `t`. It can be written when `t` is no
type with arguments of its own. -/
def layoutDecl (t : Ty) : Option StructDecl := do
  let head := typeText (fun _ s => if isAppliedName s then none else some s) 1 t
  let sd ← fromSource (memoryNames t) [] layoutSource
  let writes := (head.bind fun h => fromSource (memoryNames t)
    [("HEAD", h), ("Start", "Pointer[T, MutUntrackedOrigin]")] writtenLayoutSource).toList
  pure { ← joined (sd :: writes) with
    copying := .implicit
    conformances := ["Movable", "Copyable", "ImplicitlyCopyable", "Deinitable", "Sized", "RegisterPassable"] ++
      if writes.isEmpty then [] else ["Writable"] }

/-- The struct `Allocation[T]` for the type `t`. Its values must be given
away: it is not `Deinitable` (#2051). -/
def allocationDecl (prog : Program) (t : Ty) : Option StructDecl := do
  let sd ← fromSource (memoryNames t) [] allocationSource
  pure { sd with
    methods := sd.methods.map (FunDecl.origins prog)
    conformances := ["Movable", "Sized", "RegisterPassable", "not Deinitable"] }

/-- The struct `ThinAllocation[T]` for the type `t`, whose values must be
given away as well (#2051). -/
def thinDecl (prog : Program) (t : Ty) : Option StructDecl := do
  let sd ← fromSource (memoryNames t) [] thinSource
  pure { sd with
    methods := sd.methods.map (FunDecl.origins prog)
    conformances := ["Movable", "RegisterPassable", "not Deinitable"] }

end MojoGrimoire.Parse
