import MojoGrimoire.Check.Generics

/-!
How the values of the types of the library that own other values end (#2051).

A dictionary, a set, a deque, a linked list and the owners of a value end what they hold when they end. Where that
has a type without `Deinitable`, they have none either: a program ends them with `deinit_with`, whose function
takes each value, or only borrows it, and then the value ends as any other.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The entry for `Deinitable` in the list of traits of a type of the library that owns values of
the type `t`. -/
def heldEnd (prog : Program) (t : Ty) : Name :=
  if lacksBound prog t "Deinitable" then "not Deinitable" else "Deinitable"

/-- The destructor `d` of such a type, which it has only if values of the type `t` can be destroyed. -/
def heldDeinit (prog : Program) (t : Ty) (d : Option (List Stmt)) : Option (List Stmt) :=
  if lacksBound prog t "Deinitable" then none else d

/-- The name of the method that `deinit_with` is for a function that borrows what it is given. -/
def readEndMethod : Name := "$deinitRead"

/-- Those of the methods `fds` of such a type that a program can call when it holds values of the type `t`: none
whose argument is a function that takes them, if `t` is a type of functions with a `ref` parameter, for
no function takes these (#934). -/
def callableEnds (t : Ty) (fds : List FunDecl) : List FunDecl :=
  let takesThem : Ty → Bool
    | .fn ps .. => ps.toList.any (·.2.2 == t)
    | _ => false
  if takesReference t then fds.filter fun fd => !fd.params.any (takesThem ·.ty) else fds

/-- Whether the library's type `t` has methods of this name. -/
def endsWithRead (t : Ty) : Bool :=
  isSequenceTy t || isDictTy t || isSetTy t || match t with
    | .struct s => (genericOf? s).any [sharedOwner, singleOwner].contains
    | _ => false

/-- The name of the method that `deinit_with` is for a function of the type `t`: one more for each
way in which it can take one of a key and a value and borrow the other. -/
def readEndName (t : Option Ty) : Name :=
  match t with
  | some (.fn ps ..) => match ps.toList.map (·.2.1 == .read) with
    | [true] | [true, true] => readEndMethod
    | [true, false] => readEndMethod ++ "Key"
    | [false, true] => readEndMethod ++ "Value"
    | _ => "deinit_with"
  | _ => "deinit_with"

/-- Whether a function of the type `t` only borrows an argument that must be destroyed by a call. -/
def keepsExplicit (prog : Program) : Ty → Bool
  | .fn ps _ _ => ps.toList.any fun p => p.2.1 == .read && lacksBound prog p.2.2 "Deinitable"
  | _ => false

end MojoGrimoire.Check
