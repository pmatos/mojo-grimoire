import MojoGrimoire.Core.Equality

/-!
The declarations of the core calculus: functions, structs and programs.

A struct declares its fields, whether its values can be copied, and its
lifecycle methods. Every struct can be moved: Mojo synthesizes a move
initializer for a struct that declares no conformance, and the core
calculus has no immovable struct. Copy and move initializers are always
the synthesized ones.
-/

namespace MojoGrimoire.Core

/-- A parameter: its convention, its name and its type. -/
structure Param where
  conv : Conv
  name : Name
  ty : Ty
  deriving BEq

/-- A function: its name, parameters, result type, body and origin. A
function that returns nothing has the result type `noneType`. A function
whose `origin` is `some os` returns a reference into the values of its
parameters named `os`, Mojo's `-> ref [a, b] T`; one whose origin is `none`
returns a value. A method is a function whose first parameter is `self`; an
initializer is a method whose `self` has the convention `out`. -/
structure FunDecl where
  name : Name
  params : List Param
  result : Ty
  body : List Stmt
  origin : Option (List Name) := none
  deriving BEq

/-- How the values of a struct can be copied: not at all, only with an
explicit `.copy()` (Mojo's `Copyable`), or also implicitly (Mojo's
`ImplicitlyCopyable`). -/
inductive Copying where
  | none
  | explicit
  | implicit
  deriving DecidableEq, Repr

/-- A struct: its name and fields, how its values can be copied, whether it is
`@fieldwise_init`, its optional `__init__`, the last one it declares, the
body of its optional `__deinit__(deinit self)`, its other methods, and the
`__init__`s it declares before the last, `replacedInits`. The model calls
none of those: two initializers are overloads, outside the subset (#417),
or a pair the compiler rejects (#419). Only the check that an initializer
repeats the one that `@fieldwise_init` synthesizes reads them (#449).
`registerPassable` holds when it declares `TrivialRegisterPassable`: Mojo
then uses its values by value, as it does an `Int`'s (#217). -/
structure StructDecl where
  name : Name
  fields : List (Name × Ty)
  copying : Copying
  fieldwiseInit : Bool
  init : Option FunDecl
  deinit : Option (List Stmt)
  methods : List FunDecl
  replacedInits : List FunDecl := []
  registerPassable : Bool := false
  deriving BEq

/-- A member of a struct, where its declaration stands in the source: its
`i`-th field, its `__init__`, its `__deinit__`, or its `i`-th other
method. -/
inductive Member where
  | field (i : Nat)
  | init
  | deinit
  | method (i : Nat)
  deriving BEq, Repr

/-- A declaration of a program, where it stands in the source: its `i`-th
function, or its `i`-th struct, with the order of its members. -/
inductive Decl where
  | func (i : Nat)
  | struct (i : Nat) (members : List Member)
  deriving BEq, Repr

/-- A program: its structs and its functions. It runs by calling `main`.
The parser also records the order of its declarations in the source,
`order`, since the compiler reports some errors in that order (#96). -/
structure Program where
  structs : List StructDecl
  funs : List FunDecl
  order : List Decl := []
  deriving BEq

/-- The order of the members of the struct `sd` when none was recorded:
its fields, then its `__init__`, its `__deinit__` and its other methods. -/
def StructDecl.defaultMembers (sd : StructDecl) : List Member :=
  (List.range sd.fields.length).map .field ++ (sd.init.map fun _ => Member.init).toList ++
    (sd.deinit.map fun _ => Member.deinit).toList ++ (List.range sd.methods.length).map .method

/-- Whether these indices visit exactly the entries of a list of length
`size`, each once. The parser numbers each kind of declaration in source
order, so its indices already equal the range. A hand-built permutation may
also visit them in a different order. -/
def completeIndices (indices : List Nat) (size : Nat) : Bool :=
  let expected := List.range size
  indices == expected || indices.mergeSort == expected

/-- Each valid index order is a permutation of all the indices in bounds. -/
theorem completeIndices_perm {indices : List Nat} {size : Nat}
    (h : completeIndices indices size = true) : indices.Perm (List.range size) := by
  simp only [completeIndices, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with same | sorted
  · rw [same]
  · rw [← sorted]
    exact (List.mergeSort_perm indices _).symm

/-- Whether the order lists every field, method and defined special member of
the struct once. The last explicit initializer occupies its source position;
the earlier initializers in `replacedInits` have no separate member entry. -/
def StructDecl.completeMembers (sd : StructDecl) (ms : List Member) : Bool :=
  completeIndices (ms.filterMap fun | .field i => some i | _ => none) sd.fields.length &&
  completeIndices (ms.filterMap fun | .method i => some i | _ => none) sd.methods.length &&
  ms.count .init == sd.init.isSome.toNat && ms.count .deinit == sd.deinit.isSome.toNat

/-- Whether the recorded order covers each declaration and its members once.
Look up structs by index in an array during the member check. -/
def Program.completeOrder (prog : Program) : Bool :=
  let structs := prog.structs.toArray
  completeIndices (prog.order.filterMap fun | .func i => some i | _ => none) prog.funs.length &&
  completeIndices (prog.order.filterMap fun | .struct i _ => some i | _ => none) structs.size &&
  prog.order.all fun
    | .func _ => true
    | .struct i ms => structs[i]?.any (·.completeMembers ms)

/-- The order used by later passes. A complete recorded order preserves the
source's order. With empty or malformed metadata, use every struct in its
default member order followed by every function (#458). -/
def Program.declOrder (prog : Program) : List Decl :=
  if !prog.order.isEmpty && prog.completeOrder then prog.order else
    ((List.range prog.structs.length).zip prog.structs).map (fun (i, sd) => .struct i sd.defaultMembers) ++
      (List.range prog.funs.length).map .func

/-- A program consisting of one function always checks that function, for
every value of its recorded declaration order. -/
theorem Program.declOrder_singleFun (prog : Program) (fd : FunDecl)
    (hs : prog.structs = []) (hf : prog.funs = [fd]) : prog.declOrder = [.func 0] := by
  unfold Program.declOrder
  split
  · rename_i h
    obtain ⟨_, h⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨h, _⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨fs, ss⟩ := Bool.and_eq_true_iff.mp h
    rw [hf] at fs
    rw [hs] at ss
    have funs := List.perm_singleton.mp (completeIndices_perm fs)
    have structs := List.perm_nil.mp (completeIndices_perm ss)
    cases ho : prog.order with
    | nil => simp [ho] at funs
    | cons d rest =>
      cases d with
      | struct i ms => simp [ho] at structs
      | func i =>
        cases rest with
        | nil => simpa [ho] using funs
        | cons d tail => cases d <;> simp [ho] at funs structs
  · simp [hs, hf]

/-- The destructor of the struct `s`, whose body is `body`, as a function. -/
def deinitDecl (s : Name) (body : List Stmt) : FunDecl :=
  ⟨"__deinit__", [⟨.deinit, "self", .struct s⟩], .noneType, body, none⟩

end MojoGrimoire.Core
