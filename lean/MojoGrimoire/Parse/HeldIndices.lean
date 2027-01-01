import MojoGrimoire.Parse.InferExpr
import MojoGrimoire.Parse.RunsCall

/-!
The index of an augmented assignment that a getter takes by `ref` (#1582).

In `s[t[k]] += v`, where the getter of `s` takes its index by value, the getter of `t` runs
once for the getter of `s` and once for its setter. Where it takes the index by `ref`, the
reference needs a place, so what the getter of `t` gives is kept in a hidden variable, and
that getter runs once. So is an index that is converted for the getter of `s`, as `1` in `s[1] += v`.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The method that reads the last part of the place `p`: of several getters, the one that takes the index. -/
def TyEnv.readingGetter (prog : Program) (env : TyEnv) (p : Place) : Name :=
  let m := match p with
    | .index _ i => getterOf i
    | _ => "__getitem__"
  match (inferExpr prog env .unknown (.place p)).1 with
  | .call f _ => match calleeMethod (f.dropPrefix changingMark).toString with
    | some (_, g, _) => if isAmbiguousName g || (overloadIndex g).isSome && baseName g == m then g else m
    | none => m
  | _ => m

/-- Whether inference made `made` from the index `i` by a conversion. -/
def convertedFrom (prog : Program) (env : TyEnv) (i made : Expr) : Bool :=
  match made with
  | .call n (_ :: _) => (findStruct prog n).any fun sd => !sd.implicitInits.isEmpty &&
      (inferExpr prog env .unknown i).2 != some (.struct sd.name)
  | _ => false

/-- The subscript `p` with its index in the hidden variable that ends in `key`, and its declaration,
when `p` is read `late` and the getter of `p` takes the index by `ref` and another getter gives it, or gives the only
element of the list that it is, or a conversion makes it. -/
def heldForRef? (prog : Program) (env : TyEnv) (late : Bool) (key : Name) : Place → Option (List Stmt × Place)
  | .index q i => do
    let (_, fd) ← declaredMethod prog (env.placeTy prog q) (getterOf i)
    let prm ← otherParam fd
    guard (late && prm.conv == .ref && !severalIndices i && !placeRunsCall (inferPlace prog env q).place)
    let given ← match prm.ty, i with
      | .list t, .list .unknown [e] => some (inferExpr prog env t e).1
      | .list _, _ => none
      | t, i => some (inferExpr prog env t i).1
    -- A setter that owns its index copies one that the conversion made.
    let kept := (declaredMethod prog (env.placeTy prog q) (setterOf i)).any fun (_, sd) =>
      (sd.params.drop 1).head?.any (·.conv == .owned) && copyingOf prog prm.ty != .implicit
    guard (getterCall prog given || !kept && convertedFrom prog env i given)
    let x := "$index" ++ key
    pure ([.decl x prm.ty (some i)], .index q (.place (.var x)))
  | _ => none

end MojoGrimoire.Parse
