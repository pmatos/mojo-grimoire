import MojoGrimoire.Parse.IteratorValues

/-!
`d.take_items()` (#1825): an iterator that takes the pairs out of the dictionary `d`, one with
each step. It holds a pointer to `d`, and pairs that it did not reach stay there.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether `p` is a value that a call or a getter of the program gives, or a part of one, which may not
change. -/
def TyEnv.givenByValue (prog : Program) (env : TyEnv) : Place → Bool
  | .index q i => (declaredMethod prog (env.placeTy prog q) (getterOf i)).any (·.2.origin.isNone) || env.givenByValue prog q
  | .field q _ => env.givenByValue prog q
  | .deref _ e => !env.refResult prog e
  | .var _ | .transferred _ => false

/-- The iterator that `p.take_items()` gives, where `p` has the type `t` of a dictionary. It may change
`p`, so making it ends the references into `p`, and is an error where `p` may
not change: a hidden method with `mut self`, `$changed`, says so. -/
def TyEnv.takenEntries? (prog : Program) (env : TyEnv) (p : Place) (t : Option Ty) (m : Name) (args : Thunk (List (Expr × Option Ty))) :
    Option (Expr × Option Ty) := do
  guard (m == "take_items")
  let t ← t
  guard (isDictTy t && !isKeywordDictTy t)
  if !args.get.isEmpty then return (wrongEntriesCall p args.get, none)
  if !env.freePlace prog p || env.givenByValue prog p then
    -- The type leaves out the pointer, which could lead to nothing that lives on.
    return (.method p "$changed" [], some (iteratorOf "_OwnedIter" [.list (← collectionEntry? prog t)]))
  let (items, u) ← env.pointerTo prog false (.place p)
  let u := iteratorOf "_TakeEntryIter" [u]
  pure (construction u [items], some u)

end MojoGrimoire.Parse
