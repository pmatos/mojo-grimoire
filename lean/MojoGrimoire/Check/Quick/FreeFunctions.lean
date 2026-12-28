import MojoGrimoire.Check.FreeFunctions
import MojoGrimoire.Check.Quick.Structs

/-!
The declarations that a call of a free function looks up, found with tables.
Most names have one declaration, and the tables of the program
(`MojoGrimoire.Core.Index`) say so without a look at every function
(`quickNamedFuns`). A pass over a program that has overloaded functions
groups them by their written names once (`FunGroups`).
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- The written name of the function that a call of `f` names. -/
def writtenCallee (f : Name) : Name :=
  if isNoMatchName f || isAmbiguousName f then markedBaseName f else baseName f

/-- Whether a function named `name` is a declaration of the written name `n`. -/
def namedAs (n name : Name) : Bool := name == n || (name.startsWith (n ++ "$") && baseName name == n)

/-- `namedFuns`, which asks the tables of the program whether the name has a
second declaration. -/
def quickNamedFuns (prog : Program) (f : Name) : List FunDecl :=
  let n := writtenCallee f
  if !hasFun prog (overloadName n 1) then (findFun prog f).toList else matchingFuns prog (namedAs n)

@[csimp] theorem namedFuns_eq_quick : namedFuns = quickNamedFuns := by
  funext prog f
  simp only [namedFuns, quickNamedFuns, hasFun_eq, writtenCallee]
  rfl

/-- The functions `fds` by the names they are declarations of (`namedAs`), each
list in the order of `fds`. -/
def groupNamed : List FunDecl → Std.HashMap Name (List FunDecl)
  | [] => ∅
  | fd :: fds =>
    let groups := groupNamed fds
    let groups := groups.insert fd.name (fd :: groups.getD fd.name [])
    let n := baseName fd.name
    if n != fd.name && namedAs n fd.name then groups.insert n (fd :: groups.getD n []) else groups

theorem groupNamed_eq (fds : List FunDecl) (n : Name) :
    (groupNamed fds).getD n [] = fds.filter (namedAs n ·.name) := by
  induction fds with
  | nil => simp [groupNamed]
  | cons fd fds ih =>
    have own : namedAs fd.name fd.name = true := by simp [namedAs]
    have other (h : fd.name ≠ n) (b : baseName fd.name ≠ n) : namedAs n fd.name = false := by
      simp [namedAs, h, b]
    simp only [groupNamed, List.filter_cons]
    split
    · rename_i h
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      rw [Std.HashMap.getD_insert]
      by_cases b : baseName fd.name = n
      · subst b
        rw [Std.HashMap.getD_insert]
        simp [h.2, Ne.symm h.1, ih]
      · rw [ite_eq_right (by simpa using b), Std.HashMap.getD_insert]
        by_cases e : fd.name = n
        · subst e
          simp [own, ih]
        · simp [e, other e b, ih]
    · rename_i h
      rw [Std.HashMap.getD_insert]
      by_cases e : fd.name = n
      · subst e
        simp [own, ih]
      · have no : namedAs n fd.name = false := by
          by_cases b : baseName fd.name = n
          · subst b
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, not_and, Bool.not_eq_true] at h
            exact h (Ne.symm e)
          · exact other e b
        simp [e, no, ih]

/-- The functions of a program by their written names, as stored and in the
order of the declarations, and whether the two orders are one. -/
structure FunGroups where
  stored : Thunk (Std.HashMap Name (List FunDecl))
  inOrder : Thunk Bool
  ordered : Thunk (Std.HashMap Name (List FunDecl))

/-- The groups of the functions of `prog`. -/
def FunGroups.of (prog : Program) : FunGroups where
  stored := .mk fun _ => groupNamed prog.funs
  inOrder := .mk fun _ => storedOrder prog.order 0
  ordered := .mk fun _ => groupNamed (prog.declOrder.filterMap (declFun prog.funs.toArray))

/-- `namedFuns`, from the groups of the program. -/
def FunGroups.named (groups : FunGroups) (prog : Program) (f : Name) : List FunDecl :=
  let n := writtenCallee f
  if !hasFun prog (overloadName n 1) then (findFun prog f).toList else
  let found := groups.stored.get.getD n []
  if found.length ≤ 1 || groups.inOrder.get then found else groups.ordered.get.getD n []

theorem FunGroups.named_eq (prog : Program) (f : Name) :
    (FunGroups.of prog).named prog f = namedFuns prog f := by
  rw [namedFuns_eq_quick]
  simp only [FunGroups.named, FunGroups.of, quickNamedFuns, matchingFuns, Thunk.get, groupNamed_eq]

end MojoGrimoire.Check
