import MojoGrimoire.Check.Generics
import MojoGrimoire.Check.OwnedEnds
import MojoGrimoire.Parse.Dispatch
import MojoGrimoire.Parse.TupleTypes

/-!
What the methods of a dictionary, a set, a deque, a linked list and an optional value need of the types of their entries
(#1332, #2051, #2056), beyond what the types `Dict[K, V]` and `Set[T]` ask of them.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The callee of a call of the method `m` of a dictionary, a set, a deque, a linked list or an optional value
of the type `t` that may destroy a key, a value or an element, when one of these cannot be destroyed: it has a `where`
that does not hold, or, for a type parameter, is not known to (#2051). `pop` of a key alone, one of `count` arguments,
destroys the stored key and gives the value. -/
def unmetEntryMethod? (prog : Program) (t : Ty) (m : Name) (count : Nat := 2) : Option Name := do
  let .struct s := t | none
  let destroys ← [("Dict", destroyingDictMethods), ("Set", destroyingSetMethods), ("Optional", ["or_else"]),
    ("Deque", ["append", "appendleft", "extend", "extendleft", "insert", "clear"]), ("LinkedList", ["clear"])].lookup (← genericOf? s)
  -- `union` is a word of the language, so the name of the method stands in backticks.
  guard (destroys.contains (m.replace "`" ""))
  let us ← appliedArguments prog s
  let u ← (if m == "pop" && count < 2 then us.take 1 else us).find? (lacksBound prog · "Deinitable")
  pure (unmetCallee (isArchetype prog (typeName u)) m)

/-- The call of the method `m` that `unmetEntryMethod?` names, on the arguments `args`. Where nothing is
known of a type of `t`, an argument that is no value of it, or that is an error itself, comes first. A `pop` of a value of another type than the keys fits neither method of that name. -/
def unmetEntryCall? (prog : Program) (p : Place) (t : Ty) (m : Name) (typed : Thunk (List (Expr × Option Ty))) :
    Option (Expr × Option Ty) := do
  -- The arguments are looked at for these methods alone: twice at each of many nested calls takes too long.
  let _ ← unmetEntryMethod? prog t m
  let fits := match t, typed.get with
    | .struct s, [(_, some u)] => (appliedArguments prog s).bind (·.head?) == some u || u == .unknown
    | _, [_] => true
    | _, _ => false
  let f ← unmetEntryMethod? prog t m (if m == "pop" && fits then 1 else 2)
  let args := typed.get
  let .struct s := t | none
  let held := (appliedArguments prog s).getD []
  let values := args.map (·.1)
  if held.any (isArchetype prog <| typeName ·) && !["extend", "extendleft", "insert", "update"].contains m then
    if let some (e, _) := args.find? fun (e, u) => (u.isNone && e matches .method .. | .copy _) ||
        (u.any (lacksBound prog · "Copyable") && e matches .copy _ | .method _ "copy" _) then return (e, none)
    if args.any fun (_, u) => u.any fun u => u != .unknown && !held.contains u then
      return (if m == "pop" then .method p (noMatchName m) values else .call chainMisfit values, none)
  -- The two methods named `pop` are an overloaded one, of which none fits.
  pure (if m == "pop" && f == unmetCallee false m then .method p (noMatchName m) values else .call f (values.map borrowedTransfer), none)

/-- `x^.deinit_with(f)` where `f` is a variable: only the name of a function, or a closure, fits
its parameter. -/
def endedByValue? (t : Ty) (m : Name) (typed : Thunk (List (Expr × Option Ty))) : Option (Expr × Option Ty) := do
  guard (m == "deinit_with" && (t matches .list _ | .array .. || endsWithRead t || isOptionalTy t))
  let [(e@(.place _), some (.fn ..))] := typed.get | none
  pure (.call chainMisfit [e], none)

end MojoGrimoire.Parse
