import MojoGrimoire.Check.Env
import MojoGrimoire.Core.DeclOrder

/-!
The names that group free functions in the type phase (#854). A call
selects a declaration by its internal name, but looking up the written
name resolves the signatures of the group. The flow phase still visits
the declarations in source order.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The written name of an overload from the table of groups by
function index. Structs and functions without overloads have no group. -/
def funGroup (names : Array (Option Name)) : Decl → Option Name
  | .func i => names[i]?.join
  | .struct .. => none

/-- Group the free functions of each name at that name's first
declaration. Taking a function to the front of the remaining declarations
takes its later overloads with it, keeping their order. -/
def groupFuns (names : Array (Option Name)) : List Decl → List Decl
  | [] => []
  | d :: ds =>
    let rest := groupFuns names ds
    match funGroup names d with
    | none => d :: rest
    | some n =>
      let (same, other) := rest.partition (fun e => funGroup names e == some n)
      d :: (same ++ other)

/-- The declarations `ds` with the overloads of each free function together,
at the first. With no renamed overload, there is nothing to move: a
redefinition is checked at the first declaration of the name by
`laterDecls`. -/
def overloadsTogether (prog : Program) (ds : List Decl) : List Decl :=
  let names := prog.funs.map (·.name)
  let groups := (names.filter (·.contains '$')).map baseName
  if groups.isEmpty then ds else
    let keys := names.map fun n =>
      if n.contains '$' then some (baseName n) else if groups.contains n then some n else none
    groupFuns keys.toArray ds

/-- The order of the declarations in the type phase (`overloadsTogether`). -/
def typeOrder (prog : Program) : List Decl := overloadsTogether prog prog.declOrder

/-- The name of the function that stands for the default method `m` of the trait
`k`, its method at the index `i`, when what every type has from the trait is
checked. No program can write it. -/
def defaultName (k m : Name) (i : Nat) : Name := s!"{k}_{m}$of{i}"

/-- Whether `f` is the name of such a function. -/
def isDefaultName (f : Name) : Bool := (f.splitOn "$of").length > 1

/-- The name of the method of the trait `k` for which `f` stands, if that is a
`defaultName`. -/
def defaultOf? (k f : Name) : Option Name :=
  match f.splitOn "$of" with
  | [m, _] => (m.dropPrefix? (k ++ "_")).map (·.toString)
  | _ => none

/-- The order in which the declarations have their turns: that of the source,
which `declOrder` keeps only when no member of a struct is missing from it, as
one that a trait supplies is. -/
def turnOrder (prog : Program) : List Decl :=
  overloadsTogether prog (if prog.order.isEmpty then prog.declOrder else prog.order)

/-- Grouping visits exactly the original declarations, with their
multiplicities, even when the recorded order was incomplete. -/
theorem typeOrder_perm (prog : Program) : (typeOrder prog).Perm prog.declOrder := by
  have perm (names : Array (Option Name)) (ds : List Decl) : (groupFuns names ds).Perm ds := by
    induction ds with
    | nil => exact List.Perm.refl _
    | cons d ds ih =>
      rw [groupFuns]
      split
      · exact ih.cons _
      · simp only [List.partition_eq_filter_filter]
        exact ((List.filter_append_perm _ _).trans ih).cons _
  simp only [typeOrder, overloadsTogether]
  split
  · exact List.Perm.refl _
  · exact perm _ _

/-- The free function that the declaration `d` declares, if it is one. -/
def declFun (funs : Array FunDecl) : Decl → Option FunDecl
  | .func i => funs[i]?
  | .struct .. => none

/-- Whether the order lists the free functions as stored, starting at
index `i`. A prefix is enough: an incomplete order falls back to the
stored order anyway. -/
def storedOrder : List Decl → Nat → Bool
  | [], _ => true
  | .func j :: ds, i => j == i && storedOrder ds (i + 1)
  | .struct _ _ :: ds, i => storedOrder ds i

/-- The free functions whose names satisfy `keep`, in declaration order.
Only multiple matches in a permuted program require the full schedule. -/
def matchingFuns (prog : Program) (keep : Name → Bool) : List FunDecl :=
  let test := fun fd : FunDecl => keep fd.name
  let found := prog.funs.filter test
  if found.length ≤ 1 || storedOrder prog.order 0 then found
  else (prog.declOrder.filterMap (declFun prog.funs.toArray)).filter test

/-- The declarations whose signatures a call of `f` looks up. Even a
call marked as ambiguous or fitting no overload resolves its written
name. As in `candidatesIn`, the second declaration has index one.
Without that internal name the lookup keeps the ordinary `findFun`. -/
def namedFuns (prog : Program) (f : Name) : List FunDecl :=
  let n := if isNoMatchName f || isAmbiguousName f then markedBaseName f else baseName f
  let second := overloadName n 1
  if !prog.funs.any (·.name == second) then (findFun prog f).toList else
  let stem := n ++ "$"
  matchingFuns prog fun name => name == n || (name.startsWith stem && baseName name == n)

end MojoGrimoire.Check
