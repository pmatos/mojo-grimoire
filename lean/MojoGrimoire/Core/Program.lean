import Std.Data.HashMap
import Std.Data.HashSet
import MojoGrimoire.Core.Comptime
import MojoGrimoire.Core.Decorator
import MojoGrimoire.Core.Getters
import MojoGrimoire.Core.Keywords
import MojoGrimoire.Core.Pack
import MojoGrimoire.Core.Raising
import MojoGrimoire.Core.Pattern

/-!
The declarations of the core calculus: functions, structs and programs.

A struct declares its fields, whether its values can be copied, and its
lifecycle methods. One that declares no conformance can be moved.
-/

namespace MojoGrimoire.Core

/-- A parameter: its convention, its name and its type. -/
structure Param where
  conv : Conv
  name : Name
  ty : Ty
  deriving BEq

/-- The markers `m` of the parameters `ps` that stand in the text: a parameter
`*xs` has no other `*` beside it, though those after it take only their names. -/
def Markers.written (m : Markers) (ps : List Param) : Markers :=
  if ps.any fun p => (packOf? p.name).isSome then { m with star := none } else m

/-- A function: its name, parameters, result type, body and origin. A
function that returns nothing has the result type `noneType`. A function
whose `origin` is `some os` returns a reference into the values of its
parameters named `os`, Mojo's `-> ref [a, b] T`; one whose origin is `none`
returns a value. An ordinary instance method takes its receiver as
its first input. An initializer starts with `out self`. `raises` says
whether it is declared `raises`, and with which type of error, or `abi("C")`,
which the type of the function used as a value records (#418, #1907, #1918). -/
structure FunDecl where
  name : Name
  params : List Param
  result : Ty
  body : List Stmt
  origin : Option (List OriginPart) := none
  raises : Raising := .none
  deriving BEq

/-- The parameters whose values the reference that the function returns may
point into. -/
def FunDecl.originNames (fd : FunDecl) : List Name :=
  (originRoots (fd.origin.getD [])).filter (!isOpenRoot ·)

/-- The type of the errors that the function raises, if it raises any. -/
def FunDecl.error (fd : FunDecl) : Ty := fd.raises.type

/-- What the type of the function used as a value says of its calls. -/
def FunDecl.effect (fd : FunDecl) : Effect := fd.raises.effect

/-- The `out` parameter that is the function's result, if it has one: the
parameter of convention `out` other than `self`. A
call does not pass it; the function leaves the result in it, and the call
gives a value of its type. -/
def FunDecl.resultOut (fd : FunDecl) : Option Param :=
  fd.params.find? fun p => p.conv == .out && p.name != "self"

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
body of its optional destructor, `__deinit__(deinit self)` or its older
name `__del__(deinit self)`, its other methods, the `__init__`s it
declares before the last, `replacedInits`, and the destructor
declarations, which `replacedInits` holds too, after the initializers.
A construction runs those initializers under names that inference gives them
among the methods (`StructDecl.variant`, #417). The checks of the
initializers read them here, such as the check that one repeats the
initializer that `@fieldwise_init` synthesizes (#449).
`registerPassable` holds when it declares `TrivialRegisterPassable`: Mojo
then uses its values by value, as it does an `Int`'s (#217).
`conformances` holds the traits the struct declares, in the order written,
which a source program records; the checker rejects one that is not a
trait of the prelude or of the program (#435), and in the same order those
that it opts out of, `not Deinitable` (`MojoGrimoire.Core.optedOut`, #2051).
A trait of the program is a declaration of this shape too, with `trait`
set: its `conformances` are the traits it inherits, its methods its
requirements and defaults, and `required` names the methods whose body is
`...`, which a conforming struct must declare. As the type of its
defaults' `self`, it stands for any struct that conforms to it, and has
only the methods it requires, inherits or defaults (#1333).
A type parameter of a generic function is a declaration of this shape
with `archetype` set: its `conformances` are the parameter's bounds and
its methods all those its bounds require, inherit or default, every one
`required`, so that it stands for any type that meets the bounds and has
only what they promise. `statics` names the methods declared
`@staticmethod`, which take no receiver, the later ones of a name by their
`overloadName`: a call names them through the
struct, `S.m(...)`, a type parameter, or a value. `implicitInits` gives the
initializers declared `@implicit`, which a conversion calls, by their
positions among the written ones, and the position after them for the one
that `@fieldwise_init("implicit")` synthesizes. -/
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
  conformances : List Name := []
  trait : Bool := false
  required : List Name := []
  archetype : Bool := false
  statics : List Name := []
  implicitInits : List Nat := []
  deriving BEq

/-- The destructor declarations of the struct, `__deinit__` and its older
name `__del__`, in source order; the parser keeps them in `replacedInits`,
after the initializers declared before the last. -/
def StructDecl.deinitDecls (sd : StructDecl) : List FunDecl :=
  sd.replacedInits.filter fun fd => fd.name == "__deinit__" || fd.name == "__del__"

/-- The names under which a struct keeps its copy initializer,
`__init__(out self, *, copy: Self)`, and its move initializer,
`__init__(out self, *, deinit move: Self)`, among its methods: no
program can name a method so, and only copies and moves call them
(#1594). -/
def copyInitName : Name := "__init__ copy"
@[inherit_doc copyInitName] def moveInitName : Name := "__init__ move"

/-- Whether `f` names an initializer: `__init__`, one of several under its
internal name (`StructDecl.variant`), or a copy or a move initializer
(`copyInitName`). -/
def initName (f : Name) : Bool := baseName f == "__init__" || f == copyInitName || f == moveInitName

/-- Whether `f` is the internal name of an `__init__` before the last one of
its struct. -/
def replacedInitName (f : Name) : Bool := f != "__init__" && baseName f == "__init__"

/-- The struct's own copy initializer, if it declares one (`copyInitName`). -/
def StructDecl.copyInit (sd : StructDecl) : Option FunDecl :=
  sd.methods.find? (·.name == copyInitName)

/-- The struct's own move initializer, if it declares one (`moveInitName`). -/
def StructDecl.moveInit (sd : StructDecl) : Option FunDecl :=
  sd.methods.find? (·.name == moveInitName)

/-- The `__init__`s the struct declares before the last, which the parser
keeps in `replacedInits` without its destructor declarations. -/
def StructDecl.earlierInits (sd : StructDecl) : List FunDecl :=
  sd.replacedInits.filter fun fd => fd.name != "__deinit__" && fd.name != "__del__"

/-- The struct as a construction by its `k`-th overload name sees it, with
that one initializer. The last `__init__` keeps the bare name. The ones
before it come first, in their order, each a method under the overload name
of `__init__` that has its number (`MojoGrimoire.Parse.renameInits`), and
then the one that `@fieldwise_init` synthesizes beside a written one
(#1405). -/
def StructDecl.variant (sd : StructDecl) (k : Nat) : Option StructDecl :=
  match sd.methods.find? fun fd => initName fd.name && fd.name == overloadName "__init__" k with
  | some fd => some { sd with init := some fd }
  | none =>
    if k == sd.earlierInits.length + 1 && sd.fieldwiseInit && sd.init.isSome then
      some { sd with init := none }
    else none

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

/-- Whether the subscripts of the struct are read late: it has a getter and the
setter for it. -/
def StructDecl.readsLate (sd : StructDecl) : Bool :=
  let has (m : Name) : Bool := sd.methods.any (·.name == m)
  has "__getitem__" && has "__setitem__" || has "__getattr__" && has "__setattr__"

/-- Tables that find the declarations of the lists `structs` and `funs` by
their names, with the names that several functions have, and what the names of
methods as callees stand for (`calleeMethod`). Each table says what a search
of the lists says, and is made when it is first used. -/
structure Index where
  structs : List StructDecl
  funs : List FunDecl
  structAt : Thunk (Std.HashMap Name StructDecl)
  funAt : Thunk (Std.HashMap Name FunDecl)
  repeated : Thunk (Std.HashSet Name)
  methodAt : Thunk (Std.HashMap Name (Option (Name × Name × Bool)))
  copyInits : Bool
  moveInits : Bool
  late : Thunk Bool
  structAt_eq (s : Name) : structAt.get[s]? = structs.find? (·.name == s)
  funAt_eq (f : Name) : funAt.get[f]? = funs.find? (·.name == f)
  repeated_eq (f : Name) : repeated.get.contains f = decide (1 < (funs.filter (·.name == f)).length)
  methodAt_eq (f : Name) : ∀ m ∈ methodAt.get[f]?, calleeMethod f = m
  copyInits_eq : copyInits = structs.any (·.copyInit.isSome)
  moveInits_eq : moveInits = structs.any (·.moveInit.isSome)
  late_eq : late.get = structs.any (·.readsLate)

/-- All values of `Squash` are equal. -/
instance {α : Type} : BEq (Squash α) := ⟨fun _ _ => true⟩

/-- A program: its structs and its functions. It runs by calling `main`.
The parser also records the order of its declarations in the source,
`order`, since the compiler reports some errors in that order (#96), and
the type parameters of each generic function, `generics`: the function's
name, then each parameter's name with the traits that bound it, in the
order written, as `def g[T: K & L, U](…)` declares them (#1333). The
default values of a function's parameters, `defaults`, and the markers `/`
and `*` among them, `markers`, stand under its name, `S.m` for a method;
those of the later declarations of an overloaded name under their internal
names (`overloadName`, #1740). In a program of several files, the name of a
declaration ends in the number of its file, after `mark`, which no name of
the files holds before a digit (#1817), and `modules` gives the names of the
files as modules, by their numbers. A struct that stands for one with values
for its parameters writes itself under the name that `shown` gives, which is
empty when the model has no text for a parameter (#1814). A declaration whose parameters in
brackets are more than such type parameters has them in `signatures`
(`signatureKey`), with the claims of its `where`; `constants` holds the constants of the file and of its structs and
traits (#1814). `decorators` holds the decorators of a function or a method,
under the name that `defaults` uses, and of a struct or a trait under its
name, but for `@fieldwise_init`, `@staticmethod` and `@implicit`, which the
struct records (#1819). `imported` are the names of the library that the files
import and that no program has otherwise (#1824). `cases` says which of the
structs stand for an `enum` or a `union`, and names their cases (#1810). `copied`
holds the places that a function copies and never moves, `typeArgs` the types given to parameters. -/
structure Program where
  structs : List StructDecl
  funs : List FunDecl
  order : List Decl := []
  generics : List (Name × List (Name × List Name)) := []
  defaults : List (Name × List (Name × Expr)) := []
  index : Squash (Option Index) := Squash.mk none
  markers : List (Name × Markers) := []
  mark : String := ""
  modules : List String := []
  shown : List (Name × String) := []
  signatures : List (Name × CtSig) := []
  constants : List CtConst := []
  decorators : List (Name × List Decorator) := []
  imported : List Name := []
  cases : List CaseType := []
  copied : List (Name × Place) := []
  typeArgs : List (Name × List Ty) := []
  deriving BEq

/-- The name `n` of a declaration as its file writes it, without the number
of the file after `mark`, inside brackets too. -/
def writtenName (mark : String) (n : Name) : Name :=
  if mark.isEmpty then n else String.ofList (go false [] n.toList)
where
  /-- Copies the characters, last first, and drops the mark and the digits
  after it. `skip` holds after a dropped mark. -/
  go (skip : Bool) (acc : List Char) : List Char → List Char
    | [] => acc.reverse
    | c :: cs =>
      if skip && c.isDigit then go true acc cs
      else if c.isDigit && mark.toList.reverse.isPrefixOf acc then go true (acc.drop mark.length) cs
      else go false (c :: acc) cs

/-- Whether the declaration `n` comes from a file other than the main one:
its number is not zero. -/
def ofOtherFile (mark n : Name) : Bool :=
  match n.splitOn mark with
  | _ :: rest => !mark.isEmpty && (rest.find? fun s => (s.toList.head?.map (·.isDigit)).getD false).any (!·.startsWith "0")
  | [] => false

/-- The name with which a value of the struct `s` writes itself. -/
def Program.shownName (prog : Program) (s : Name) : String :=
  (prog.shown.lookup s).getD (Name.shown (writtenName prog.mark s))

/-- The module of the program that declares the struct or function `n`. -/
def Program.moduleOf (prog : Program) (n : Name) : String :=
  let number := if prog.mark.isEmpty then 0 else
    ((n.splitOn prog.mark).drop 1).findSome? (fun s => (String.ofList (s.toList.takeWhile (·.isDigit))).toNat?) |>.getD 0
  prog.modules.getD number "main"

/-- The name of the `i`th declaration that only checks the one named `n` of
another file, where the main file imports it: a name of the main file that no
text declares, and `n` again as written (`writtenName`). -/
def importedCheck (mark : String) (n : Name) (i : Nat) : Name := s!"{writtenName mark n}{mark}00{i}"

/-- Whether `n` is a name that `importedCheck` gives. -/
def isImportedCheck (mark n : Name) : Bool :=
  !mark.isEmpty && ((n.splitOn mark).drop 1).any (·.startsWith "00")

/-- Whether the declaration `n` comes from a file other than the main one, or
only checks one that does. -/
def isImported (mark n : Name) : Bool := ofOtherFile mark n || isImportedCheck mark n

/-- The name of the instance of the generic function `g` at the type
arguments written `args`, as an explicit call writes them:
`g[S, Int]`. -/
def instanceName (g : Name) (args : List String) : Name :=
  g ++ "[" ++ ", ".intercalate args ++ "]"

mutual
/-- The text of a type argument as a call writes it: a name, or what is no
type, an integer literal, a call such as `origin_of(x)` or one given by
keyword, `x=e`; `?` for any other expression. -/
def typeArgText : Expr → String
  | .place (.var n) => n
  | .int k => toString k
  | .call f es =>
    if let some x := keywordName? f then x ++ "=" ++ ", ".intercalate (typeArgTexts es)
    else if f.startsWith "$" then "?" else f ++ "(" ++ ", ".intercalate (typeArgTexts es) ++ ")"
  | _ => "?"

/-- The text of each of the type arguments `es`. -/
def typeArgTexts : List Expr → List String
  | [] => []
  | e :: es => typeArgText e :: typeArgTexts es
end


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

/-- Whether the struct `sd` is register-passable: it declares
`TrivialRegisterPassable` or `RegisterPassable`. -/
def passedInRegisters (sd : StructDecl) : Bool :=
  sd.registerPassable || sd.conformances.contains "RegisterPassable"

/-- Whether a value of this type needs no destruction. A fixed array
inherits this property from its elements. A String and a list each own
their allocation. -/
def trivialType (trivial : List Name) : Ty → Bool
  | .num _ | .bool | .fn .. | .noneType | .listIter _ (.pointer ..) => true
  | .struct s => trivial.contains s
  | .array t _ => trivialType trivial t
  | _ => false

/-- Structs with no destructor whose fields need no destruction either.
Each pass settles another level of nesting. Stop as soon as the set
stabilizes, after at most one round per declaration. -/
def trivialStructs (decls : List StructDecl) : List Name :=
  collect decls.length []
where
  collect : Nat → List Name → List Name
    | 0, known => known
    | n + 1, known =>
      let next := decls.filterMap fun sd =>
        if sd.deinit.isNone && sd.fields.all (trivialType known ·.2) then some sd.name else none
      if next == known then known else collect n next

/-- The destructor of the struct `s`, whose body is `body`, as a function. -/
def deinitDecl (s : Name) (body : List Stmt) : FunDecl :=
  ⟨"__deinit__", [⟨.deinit, "self", .struct s⟩], .noneType, body, none, false⟩

end MojoGrimoire.Core
