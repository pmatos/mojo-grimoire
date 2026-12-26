import MojoGrimoire.Parse.AllocationSource
import MojoGrimoire.Parse.TrivialFlags

/-!
Memory that is given back by itself (#1822), Mojo's `ManagedAllocation`.

`a^.into_managed()` makes one of an `Allocation`, and so does `ManagedAllocation(a^)`. Its destruction gives
the memory back, and destroys no value in it. So only places for values whose own destruction does nothing can be
managed.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The type of memory for values of the type `t` that is given back by itself. -/
def managedTy (t : Ty) : Ty := .struct (appliedName managedOwner [Print.tyText t])

/-- Memory that is given back by itself. -/
def managedSource : String := "
struct Managed:
    var _start: Pointer[T, MutUntrackedOrigin]
    var _layout: Layout

    def __init__(out self, var allocation: Memory):
        self._layout = allocation.layout()
        self._start = allocation^.unsafe_leak()

    def __deinit__(deinit self):
        self._start._free()

    def __len__(self) -> Int:
        return self._layout._length

    def layout(self) -> Layout:
        return self._layout

    def unsafe_ptr(ref self) -> Pointer[T, origin_of(self)]:
        return self._start._held()
"

/-- What an `Allocation` has whose memory can be managed. -/
def intoManagedSource : String := "
struct Memory:
    def into_managed(var self) -> Managed:
        return Managed(self^)
"

/-- What the names in these texts stand for, for values of the type `t`. -/
def managedNames (t : Ty) : List (Name × Ty) := ("Managed", managedTy t) :: memoryNames t

/-- Whether memory for values of the type `t` can be managed: their destruction does nothing. -/
def managed (prog : Program) (t : Ty) : Bool :=
  triviallyFlag prog "__unsafe_is_trivially_deinitable" (prog.structs.length + 20) t == some true

/-- The struct `ManagedAllocation[T]` for the type `t`. -/
def managedDecl (prog : Program) (t : Ty) : Option StructDecl := do
  let sd ← fromSource (managedNames t) [] managedSource
  pure { sd with
    methods := sd.methods.map (FunDecl.origins prog)
    conformances := ["Movable", "Deinitable", "Sized", "RegisterPassable"] }

/-- The struct `Allocation[T]` for the type `t` (`allocationDecl`), with the method `into_managed` where there is
one (`managed`). -/
def ownMemoryDecl (prog : Program) (t : Ty) : Option StructDecl := do
  let sd ← allocationDecl prog t
  joined (sd :: if managed prog t then (fromSource (managedNames t) [] intoManagedSource).toList else [])

end MojoGrimoire.Parse
