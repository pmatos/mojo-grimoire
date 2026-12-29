import MojoGrimoire.Elab.Live
import MojoGrimoire.Elab.Valued

/-!
Extending the scope. Refresh each of the four indexes against its own
list. In particular a reference without a type still contributes an
alias and origins, and a pointer can change the entire alias list.
An unindexed caller that wants just the type environment can discard
the other half of the result without constructing tables.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check BlockTable

/-- The types of the variables declared so far, by name. -/
abbrev TyEnv := List (Name × Ty)

def Slots.typeAt (sl : Slots) (env : TyEnv) : Name → Option Ty :=
  BlockTable.read sameTypes sl.scope.types env

theorem Slots.typeAt_eq (sl : Slots) (env : TyEnv) (x : Name) :
    sl.typeAt env x = env.lookup x := rfl

def Slots.indexed (sl : Slots) (env : TyEnv) : Slots :=
  {sl with scope := ⟨seed sl.aliases, seed sl.binds, seed sl.targets, seed env⟩}

theorem Slots.indexed_eq (sl : Slots) (env : TyEnv) : sl.indexed env = sl := by
  unfold Slots.indexed
  congr 1
  exact Subsingleton.elim _ _

def refreshed (pair : Slots × TyEnv) : Slots × TyEnv :=
  let (sl, env) := pair
  let c := sl.scope
  ({sl with scope :=
      ⟨update sameAliases c.aliases sl.aliases, update sameBinds c.binds sl.binds,
       update sameTargets c.targets sl.targets, update sameTypes c.types env⟩}, env)

theorem refreshed_eq (pair : Slots × TyEnv) : refreshed pair = pair := by
  obtain ⟨sl, env⟩ := pair
  exact Prod.ext (congrArg (fun c => {sl with scope := c}) (Subsingleton.elim _ sl.scope)) rfl

/-- The place that a reference bound to `e` is bound to (`Slots.targets`):
a direct target (`directTarget`), with a reference it
starts from replaced by its own target; none when it starts from a
reference that may point into several places. -/
def refTarget (sl : Slots) : Expr → Option Place
  | .place p => do
    let q ← directTarget p
    let (x, path) := splitPlace q
    match sl.alias x, sl.target x with
    | none, _ => some q
    | some _, some o => some (graftPlace o path)
    | some _, none => none
  | _ => none

/-- The slots that a variable of the type `t`, which holds iterators or
pointers, keeps alive: those of the lists that its value `init` goes
through, and what the pointers may point to (#1822). -/
def heldSlots (sl : Slots) (t : Ty) (init : Option Expr) : List Place :=
  if iteratorArray t then (init.toList.flatMap iteratorSources).flatMap sl.of else sl.pointed t

/-- The slots `sl` after the statement `s`, which declares the variables `new`, with the variables that hold no
value then. -/
def Slots.past (prog : Program) (env new : TyEnv) (sl : Slots) (s : Stmt) : Slots :=
  { sl with anywhere := anyHolders new ++ sl.anywhere, looked := anyPointers new ++ sl.looked, unvalued := .mk fun _ => ((unvaluedAfter prog env sl.unvalued.get s).1).getD [] }

end MojoGrimoire.Elab
