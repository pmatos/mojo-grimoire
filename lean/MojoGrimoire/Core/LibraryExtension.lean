import MojoGrimoire.Core.Extension
import MojoGrimoire.Core.Library
import MojoGrimoire.Core.Optional
import MojoGrimoire.Core.TextView
import MojoGrimoire.Core.Tuple
import MojoGrimoire.Core.Vector

/-!
The members that extensions give the types of the library (#2503).

The program declares no such type, so a member stands in it as a function or a constant of
the file, under a name that no program can write and that says whose member it is. The parameters of the
type come first among its own, each to be inferred.
-/

namespace MojoGrimoire.Core

/-- The name of the member `m` that extensions give the type `target` of the library. -/
def libraryMemberName (mark : String) (target m : Name) : Name := m ++ mark ++ "l" ++ target

/-- The name of the constant `m` that the extension number `e` gives the type `target` of the library. -/
def libraryConstantName (mark : String) (target m : Name) (e : Nat) : Name :=
  libraryMemberName mark target m ++ mark ++ "e" ++ toString e

/-- The name of the initializers of an extension that are static methods, or make a value of another type. -/
def freeInitName (mark : String) : Name := "init" ++ mark ++ "s"

/-- The methods that the language makes for a struct with a trait, which an extension may declare beside them. -/
def madeMethods : List (Name × Name) := [("copy", "Copyable"), ("write_to", "Writable"), ("write_repr_to", "Writable")]

/-- The name of the method `m` of `madeMethods` that an extension gives a struct. -/
def besideMadeName (mark : String) (m : Name) : Name := m ++ mark ++ "c"

/-- The member of a type of the library whose name in the program is `g`, if it is one that an extension gives. -/
def libraryMember? (mark : String) (g : Name) : Option Name :=
  match g.splitOn (mark ++ "l") with
  | [m, target] => if m.isEmpty || target.isEmpty then none else some m
  | _ => none

/-- The type of the library whose member the declaration `x` is that an extension gives it, and whether that is an
initializer. -/
def extendedBy? (x : Name) : Option (Name × Bool) :=
  match x.splitOn "__l" with
  | [m, rest] => some ((rest.takeWhile (· != '_')).toString, m.startsWith "__init__")
  | _ => none

/-- The callee that holds a value as the language reads it, then its type and the arguments as they are written, where
an initializer of an extension may make it. -/
def extendedMake : Name := "$extendedmake"

/-- The parameters of the types of the library that an extension names, each with its bounds; one that starts
with `*` takes any number. A literal's type has one that is the type itself. -/
def libraryParams : List (Name × List (Name × String)) :=
  let element := "Movable & Equatable & Hashable"
  let key := "Copyable & Deinitable & Equatable & Hashable"
  [("List", [("T", "AnyType")]), ("Optional", [("T", "AnyType")]), ("Dict", [("K", element), ("V", "Movable")]),
   ("Array", [("T", "AnyType"), ("length", "Int")]), ("SIMD", [("dtype", "DType"), ("length", "Int")]),
   ("Tuple", [("*Ts", "Movable")]), ("Variant", [("*Ts", "Movable")]), ("Set", [("T", element)]),
   ("Deque", [("ElementType", "Movable")]), ("LinkedList", [("ElementType", "Movable")]), ("Counter", [("V", key)]),
   ("OwnedPointer", [("T", "AnyType")]), ("ArcPointer", [("T", "AnyType")]), ("ComplexSIMD", [("dtype", "DType"), ("length", "Int")]),
   ("Span", [("mut", "Bool"), ("T", "AnyType"), ("origin", "Origin[mut=mut]")]),
   ("Pointer", [("mut", "Bool"), ("T", "AnyType"), ("origin", "Origin[mut=mut]")]),
   ("IntLiteral", [("value", "AnyType")]), ("FloatLiteral", [("value", "AnyType")]), ("StringLiteral", [("value", "AnyType")]),
   ("String", []), ("Bool", []), ("NoneType", []), ("Error", []), ("Codepoint", []), ("Path", []), ("DType", []), ("Slice", []),
   ("SpinWaiter", []), ("BlockingSpinLock", []), ("BlockingScopedLock", [("origin", "MutOrigin")]),
   ("Mutex", [("T", "Deinitable")]), ("LockGuard", [("T", "Deinitable"), ("origin", "MutOrigin")])]

/-- The types of `libraryParams` whose parameters are only inferred, so that brackets give them by their names. -/
def onlyInferred : List Name := ["BlockingScopedLock"]

/-- The names of the parameters of the type `target` of the library. -/
def libraryParamNames (target : Name) : List Name :=
  ((libraryParams.lookup target).getD []).map fun (x, _) => ((x.dropPrefix? "*").map (·.toString)).getD x

/-- Whether the type `target` of the library is that of a literal. -/
def isLiteralTarget (target : Name) : Bool := ["IntLiteral", "FloatLiteral", "StringLiteral"].contains target

/-- The name by which an extension names the type `t`, if it is one of the library. -/
def libraryName? (t : Ty) : Option Name :=
  match t with
  | .list _ => some "List"
  | .array .. => some "Array"
  | .string => some "String"
  | .str _ => some "StringLiteral"
  | .bool => some "Bool"
  | .num _ => some "SIMD"
  | .noneType => none
  | .listIter (.struct "$text") _ => none
  | .listIter _ (.view _) => some "Span"
  | .listIter _ (.pointer ..) => some "Pointer"
  | .fn _ r _ => appliedGeneric? r
  | .struct s =>
    let s := heldStruct s
    if t.vector?.isSome then some "SIMD" else (genericOf? s).orElse fun _ => some (s.dropSuffix "$builtin").toString
  | _ => none

/-- The names of the types of the library that extensions of the program extend. A struct of the program has the number
of its file in its name. -/
def Program.extendedLibrary (prog : Program) : List Name :=
  if prog.mark.isEmpty then [] else
  ((prog.extensions.map (·.target)).filter fun x => (libraryParams.lookup x).isSome).eraseDups

end MojoGrimoire.Core
