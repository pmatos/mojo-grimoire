import MojoGrimoire.Parse.EndsSource
import MojoGrimoire.Parse.ListCalls

/-!
Which function `c^.deinit_with(f)` calls for a closure `f` (#2051), where `c` is an array, a dictionary, a set, a deque, a
linked list, an optional value, a variant or the owner of a value.

A function without captures is an argument of the method. A closure refers to variables of the function around
it, so a function of its own ends the value and passes them on (`endedSource`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- What the number of a type and the number of types are in the name of a function that ends a variant, and how the
closure takes an entry in that of one that ends a dictionary (`endedLines`). -/
def heldNumber (k n : Nat) : List Ty := [.array .noneType k, .array .noneType n]

/-- The call that stands for `p.m(f)`, of a value of the type `pt`, where `m` is `deinit_with` and `f` a closure. -/
def TyEnv.closureEnd? (prog : Program) (env : TyEnv) (pt : Option Ty) (p : Place) (m : Name)
    (args : Thunk (List TypedArg)) : Option (Expr × Option Ty) := do
  guard (m == "deinit_with" || m.startsWith (variantMethod "deinit_with" []))
  let t ← pt
  let (_, some f@(.struct s)) :: _ := args.get | none
  let call ← (structNamed prog s).bind fun sd => sd.methods.find? (·.name == "__call__")
  let taken := if isDictTy t then 2 else 1
  let given := (call.params.drop 1).take taken
  let number ← match variantTypes? prog t with
    | some us => (us.findIdx? fun u => given.any (·.ty == u)).map (heldNumber · us.length)
    | none =>
      let over (k : Nat) := if given[k]?.any (·.conv == .owned) then k + 1 else 0
      let lost := if over 0 + over 1 == 0 && lacksBound prog t "Deinitable" then 4 else over 0 + over 1
      some (if isDictTy t then heldNumber lost 2 else [])
  guard (endedLines t 0 0 id).isSome
  let held := (call.params.drop (1 + taken)).flatMap fun p => [if p.conv == .mutable then .bool else .noneType, .struct p.name, p.ty]
  let self : Expr := match p with | .transferred q => .transfer q | .deref _ e => e | p => .place p
  env.listFunction prog "ownerEachClosure" m t ((if call.effect == .plain && given.length == taken then f else .noneType) :: held ++ number)
    true .noneType ((true, t, (self, pt)) :: args.get.map (false, .unknown, ·))

end MojoGrimoire.Parse
