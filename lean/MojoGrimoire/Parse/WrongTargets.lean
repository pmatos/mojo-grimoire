import MojoGrimoire.Parse.InferUnpack

/-!
Targets that find no place (#1810).

A target is an expression, whatever stands before it. `var` and `ref` declare the
names that stand alone in it or among the parts of a pattern, and mean nothing
to a place that exists already. One that a call finds is found when the value is
there with such a word before it (`lateTarget`), and before the value without one.

An expression that finds no place, as `1` or `{x=a}`, is read as a value and then
the program is rejected. What stands on the right of the `=` comes before what
is wrong in a target in braces, in a target with `var` or `ref`, and in a tuple,
which is one value as soon as one of its parts is no place.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The call that gives the value in which the place `p`, a field, lies. -/
def fieldOfCall? : Place → Option Expr
  | .field p _ => fieldOfCall? p
  | .deref _ e => some (lateValue e)
  | _ => none

/-- Whether the target `p` finds no place: an expression that gives a value of its
own, or a field of one. -/
def TyEnv.findsNone (env : TyEnv) (prog : Program) (p : Place) : Bool :=
  match fieldOfCall? (latePlace p) with
  | none | some (.place _) | some (.transfer _) => false
  | some e => !env.refResult prog (inferExpr prog env .unknown e).1

/-- The target `p` as the value that it is where it finds no place. -/
def targetValue (p : Place) : Expr :=
  match latePlace p with
  | .deref _ e => e
  | p => .place p

/-- The statements that read the targets `es`, which find no place, as values, and
then fail: an assignment changes a value that nothing holds. -/
def wrongTargets (es : List Expr) : List Stmt :=
  let held := es.flatMap fun e => match e with
    | .call f as => if f == setCall || f == dictCall then as else [e]
    | e => [e]
  held.map .expr ++ [.decl "_" (indexErrorType (.immutablePlace (.var "_"))) none]

/-- The parts of the pattern `ms` for a tuple as the values that they are
where the tuple is one. The names that the pattern declares are none. -/
def readParts (ms : List Stmt) : List Expr :=
  let declares := ms.any fun
    | .decl x .. | .refDecl x _ => !isUnpacked x && !isHeldSequence x
    | _ => false
  (ms.filter fun s => (patternOwner? s).any isUnpacked).filterMap fun
    | .assign p _ => some (targetValue p)
    | .discard _ => if declares then none else some (.place (.var "_"))
    | _ => none

/-- What the statement `s`, before the statements `rest`, stands for where it
stores into a target that finds no place (`findsNone`), or into one that is
found after the value (`lateTarget`). -/
def TyEnv.wrongTarget? (env : TyEnv) (prog : Program) (s : Stmt) (rest : List Stmt) : Option (List Stmt) :=
  match s with
  | .expr (.call "$late" [e]) => some (if env.findsNone prog (.deref "" e) then wrongTargets [e] else [.expr e])
  | .expr (.call "$length" [.place (.var h), _, _]) =>
    -- In a `for`, a part that finds no place comes before what the length may raise.
    -- What an assignment takes apart is held just before a pattern in it.
    let nested := match env.vars with
      | _ :: (x, _) :: _ => isUnpacked x || isHeldSequence x
      | _ => false
    if nested || !h.startsWith (nestedName sequenceName unpackName 0) then none else
    rest.findSome? fun
      | s@(.assign p _) => if patternOwner? s == some h && env.findsNone prog p then some (wrongTargets [targetValue p]) else none
      | _ => none
  | .assign p v =>
    if (patternOwner? s).isSome then
      if env.findsNone prog p then some (wrongTargets [targetValue p]) else none
    else match p with
      | .deref _ (.call "$late" _) =>
        if env.findsNone prog p then some (.discard v :: wrongTargets [targetValue p]) else
        let p := latePlace p
        some [.decl lateTarget ((inferPlace prog env p).ty.getD .unknown) (some v), .assign p (.transfer (.var lateTarget))]
      | .deref _ e@(.call f _) => if f == setCall || f == dictCall then some (.discard v :: wrongTargets [e]) else none
      | _ => none
  | .refDecl x (.place p) =>
    if x.startsWith placeName && env.findsNone prog p then some (wrongTargets [targetValue p]) else none
  | .decl h _ (some v) => do
    guard (isUnpacked h && (patternOwner? s).isNone)
    let ms := (patternSplit rest).1
    guard (ms.any fun
      | s@(.assign p _) => (patternOwner? s).any isUnpacked && env.findsNone prog p
      | _ => false)
    let u := (inferExpr prog env .unknown v).2.getD .unknown
    match tupleTypes? prog u with
    | some ts =>
      let named := ms.any fun | .decl x .. => !isUnpacked x && !isHeldSequence x | _ => false
      if named && ts.length != (partsOf h ms).length then some [.discard v, .decl (h ++ "!") .unknown none]
      else some (.discard v :: wrongTargets (readParts ms))
    | none => if u == .unknown then some (.discard v :: wrongTargets (readParts ms)) else none
  | _ => none

end MojoGrimoire.Parse
