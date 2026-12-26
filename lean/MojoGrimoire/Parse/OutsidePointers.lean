import MojoGrimoire.Parse.Infer
import MojoGrimoire.Elab.Origins
import MojoGrimoire.Check.PointerCalls

/-!
The pointers that a program may hold where the model does not follow them
(#1822), which are outside the subset: those that the text of a type hides.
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

/-- What is outside the subset in a new variable of the type `t`, for the pointers that it holds. -/
def pointersOutside (t : Ty) : Option String := if hidesPointer t then some outsideHeldPointer else none

/-- Whether some line of the tokens `toks` without a `for` calls what makes an iterator of the library
(#1825). The functions that the program declares are none of these. -/
def iterates (toks : List Token) : Bool :=
  let pairs := toks.zip (toks.drop 1)
  let declared := pairs.filterMap fun (t, u) => match t.tok, u.tok with
    | .ident "def", .ident x => some (x, u.line)
    | _, _ => none
  let calls := pairs.filterMap fun (t, u) => match t.tok, u.tok with
    | .ident x, .sym "(" =>
      if ["keys", "values", "items"].contains x && !declared.contains (x, t.line) ||
          (["iter", "reversed", "range"] ++ iteratorFunctions ++ iterationFunctions).contains x && (declared.lookup x).isNone
        then some t.line else none
    | _, _ => none
  !calls.isEmpty &&
    let loops := toks.filterMap fun t => if t.tok == .ident "for" then some t.line else none
    calls.any (!loops.contains ·)

/-- Whether the program `prog` with the tokens `toks` may pass a pointer, a
view or a t-string for a type parameter: it has one, and names a type of these or makes a
view or a t-string, or an iterator elsewhere than on the line of a `for` (`iterates`). The type names places,
which only compile-time code takes out of it (`MojoGrimoire.Comptime.closedParams`, #1822). -/
def passesOrigins (prog : Program) (toks : List Token) : Bool :=
  !prog.generics.isEmpty &&
    (iterates toks || toks.any (fun t => match t.tok with
      | .ident x => (viewName? x).isSome || x == "StringSpan" || (Check.pointerNames.lookup x).isSome
      | _ => false) ||
    (programCallNames prog).any fun m => (Check.ViewOp.ofMethod m).isSome || (m.startsWith "__getitem__[") || m == templateCall)

end MojoGrimoire.Parse
