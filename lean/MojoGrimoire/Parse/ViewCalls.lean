import MojoGrimoire.Parse.IteratorNames
import MojoGrimoire.Parse.ListCalls
import MojoGrimoire.Parse.Numbers
import MojoGrimoire.Parse.Slices

/-!
The methods of a view of elements that other operations give (#1225):
`__reversed__`, `as_imm`, the same view that only reads, `unsafe_subspan`, a slice, and
`binary_search_by`, which a text of the library declares
(`MojoGrimoire.Parse.searchSource`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- What the call `p.m(args)` of a method of a view, of the type `pt`, runs on the inferred
arguments, with its type. A call whose arguments do not fit stays as it is, for the
checker. The offset of `unsafe_subspan` is evaluated before its length. -/
def TyEnv.viewMethodCall (prog : Program) (env : TyEnv) (pt : Option Ty) (p : Place) (m : Name)
    (args : Thunk (List TypedArg)) : Option (Expr × Option Ty) := do
  let some self@(.listIter t (.view _)) := pt | none
  guard (!isTextSpan self)
  match m, args.get with
  | "__reversed__", [] => pure (.call reversedArgument [typedArgument self (.place p)], some (.listIter t .backward))
  | "as_imm", [] => pure (readingView (.place p), some (.listIter t (.view .reading)))
  -- Both arguments are given by name, and any others do not fit.
  | "unsafe_subspan", rs => pure (.method p m (rs.drop (if rs.length == 2 then 1 else 0) |>.map (·.1)), some self)
  | "$given offset,length unsafe_subspan", [(offset, some t), (length, some u)] =>
    if t != .int || u != .int then return (.method p "unsafe_subspan" [offset, length], some self)
    let rest := sliceCall p (some offset) none none
    pure (sliceCall (.deref "$refRest" rest) none (some length) none, some self)
  | "binary_search_by", (f, u) :: held =>
    let run (g : Name) (more : List Ty) (f : TypedArg) := env.listFunction prog g m t more true (.struct (optionalName "Int"))
      ((false, self, (.place p, pt)) :: (f :: held).map (false, .unknown, ·))
    let closure := do
      let some (.struct s) := u | none
      let call ← (← structNamed prog s).methods.find? (·.name == "__call__")
      guard (call.effect == .plain && call.result == .int)
      pure call
    -- The variables that a closure refers to come after it. A function by its name fits, and no variable that holds one.
    let named := match f with
      | .funRef _ => true
      | .place (.var x) => (env.lookup x).isNone
      | _ => false
    match closure with
    | some call => run "viewSearchClosure" (u.toList ++ heldTypes call) (f, u)
    | none => guard held.isEmpty; run "viewSearch" [] (if named then (f, u) else (.bool false, some .bool))
  | _, _ => none

end MojoGrimoire.Parse
