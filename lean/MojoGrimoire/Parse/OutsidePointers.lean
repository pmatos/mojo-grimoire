import MojoGrimoire.Parse.Infer
import MojoGrimoire.Elab.Origins
import MojoGrimoire.Check.PointerCalls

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

/-- What a pointer to any origin does outside the subset beside a value whose end shows
(#1822). Each use of a variable that holds one counts as a use of every variable in scope, but
one that only looks at the pointer is none, and a call that is given such a pointer that no
variable holds is one. -/
def outsideAnyPointer := "this use of a pointer to any origin beside a value that is destroyed"

/-- Whether the end of a value of the type `t` runs code. -/
def endShows : Ty → Bool
  | t@(.struct _) => (rangeType? t).isNone
  | .list t | .array t _ => endShows t
  | _ => false

/-- Whether the end of a variable of `env` shows. -/
def TyEnv.endsShow (env : TyEnv) : Bool :=
  env.vars.any fun (x, t) => endShows t && !env.readParams.contains x

/-- Whether `e` is a variable that holds a pointer to any origin, or a part of one. -/
def TyEnv.holdsAny (env : TyEnv) : Expr → Bool
  | .place p | .copy p | .transfer p => (env.lookup (Elab.rootOf p)).any Elab.namesAny
  | _ => false

/-- What is outside the subset in a new variable of the type `t`, for the pointers that it holds. -/
def pointersOutside (t : Ty) : Option String := if hidesPointer t then some outsideHeldPointer else none

/-- What is outside the subset in the value `e` that a statement only looks at when a pointer
to any origin is in it. -/
def TyEnv.pointerValueOutside (env : TyEnv) (e : Expr) : Option String :=
  if env.holdsAny e && env.endsShow then some outsideAnyPointer else none

/-- What is outside the subset in the assignment of `e` to the place `p`, for a pointer to any origin. A
variable whose type names an origin takes none, which is an error of the program. -/
def TyEnv.pointerAssignOutside (env : TyEnv) (p : Place) (e : Expr) : Option String :=
  if (env.lookup (Elab.rootOf p)).any (!Elab.namesAny ·) then none else env.pointerValueOutside e

/-- What is outside the subset in the value `e` of a new variable, for a pointer to any origin that another
value holds. The copy of the pointer itself is no use of what it may point to. -/
def TyEnv.heldCopyOutside (env : TyEnv) (e : Expr) : Option String :=
  match e with
  | .place (.var x) | .copy (.var x) => if (env.lookup x).any Elab.pointsAnywhere then none else env.pointerValueOutside e
  | e => env.pointerValueOutside e

/-- What is outside the subset in a call of the method `m` of a value of the type `t`, which may only
look at a pointer to any origin (`MojoGrimoire.Check.looksOnly`). -/
def TyEnv.pointerLookOutside (env : TyEnv) (t : Option Ty) (m : Name) : Option String :=
  if t.any (fun t => Elab.namesAny t && Check.looksOnly t m && !Check.pointeeMethod m) && env.endsShow then
    some outsideAnyPointer else none

/-- What is outside the subset in the operand `e` of a call, passed for the parameter `prm`,
for the pointers that it holds. -/
def TyEnv.pointerArgOutside (env : TyEnv) (prog : Program) (prm : Option Param) (e : Expr) : Option String :=
  if !env.holdsAny e && env.endsShow && (prm.any (Elab.namesAny ·.ty) ||
      (e matches .call .. | .method ..) && (env.leafTy prog e).any Elab.namesAny)
    then some outsideAnyPointer else none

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
