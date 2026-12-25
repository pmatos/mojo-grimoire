import MojoGrimoire.Parse.Infer

/-!
The pointers that a program may hold where the model does not follow them
(#1822), which are outside the subset: one that the text of a type hides, and
one to any origin beside a value whose end shows.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- A pointer in a collection, such as a dictionary, is outside the subset
(#1822): the text that names such a type hides what the pointer may point to. -/
def outsideHeldPointer := "a collection that holds a pointer"

/-- Whether the type `t` holds a pointer where `holdsPointer` does not see
it. One to memory that no variable is known to hold keeps nothing alive. -/
def hidesPointer : Ty → Bool
  -- The owners of a value are structs, whose text ends in the same letters.
  | .struct s =>
    let count (part : String) := (s.splitOn part).length - 1
    -- A pointer to memory that no variable holds keeps nothing alive (#2086).
    let free := count "UntrackedOrigin]" + count "StaticOrigin]"
    isAppliedName s && !isTupleName s && !isOptionalName s && count "Pointer[" + count "CStringSpan[" > count s!"{sharedOwner}[" + count s!"{singleOwner}[" + free
  | .list t | .array t _ | .listIter t _ => hidesPointer t
  | _ => false

/-- A pointer to any origin beside a value whose end shows is outside the
subset (#1822): each use of the pointer keeps every variable in scope
alive. -/
def outsideAnyPointer := "a pointer to any origin beside a value that is destroyed"

/-- Whether the type `t` is that of a pointer that may point to any
variable. -/
def pointsAnywhere (t : Ty) : Bool := t matches .listIter _ (.pointer _ .any)

/-- Whether the end of a value of the type `t` runs code. -/
def endShows : Ty → Bool
  | t@(.struct _) => (rangeType? t).isNone
  | .list t | .array t _ => endShows t
  | _ => false

/-- What is outside the subset in a new variable of the type `t`, for the
pointers that it or a variable in scope holds. -/
def TyEnv.pointersOutside (env : TyEnv) (t : Ty) : Option String :=
  if hidesPointer t then some outsideHeldPointer
  else if pointsAnywhere t && env.vars.any (endShows ·.2) || endShows t && env.vars.any (pointsAnywhere ·.2)
  then some outsideAnyPointer else none

/-- What is outside the subset in an argument passed for the parameter `prm`,
for the pointers that it holds. -/
def TyEnv.pointerArgOutside (env : TyEnv) (prm : Option Param) : Option String :=
  if prm.any (pointsAnywhere ·.ty) && env.vars.any (endShows ·.2) then some outsideAnyPointer else none

/-- Whether the program `prog` with the tokens `toks` may pass a pointer or a
view for a type parameter: it has one, and names a type of these or makes a
view. The type names places, which only compile-time code takes out of it
(`MojoGrimoire.Comptime.closedParams`, #1822). -/
def passesOrigins (prog : Program) (toks : List Token) : Bool :=
  !prog.generics.isEmpty &&
    (toks.any (fun t => match t.tok with
      | .ident x => ["Span", "StringSpan"].contains x || (Check.pointerNames.lookup x).isSome
      | _ => false) ||
    (programCallNames prog).any fun m => (Check.ViewOp.ofMethod m).isSome || (m.startsWith "__getitem__["))

end MojoGrimoire.Parse
