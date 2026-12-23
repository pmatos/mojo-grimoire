import MojoGrimoire.Core.Library
import MojoGrimoire.Core.Optional
import MojoGrimoire.Parse.Defaults
import MojoGrimoire.Parse.Implicit

/-!
The constructors, operators and methods of a list that a text of the
library declares (#1891, `MojoGrimoire.Parse.listSource`): which one a
call or an operator runs, and what its arguments become.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- An inferred argument with the type that a variable holding it has. -/
abbrev TypedArg := Expr × Option Ty

/-- The inferred argument `r` for a parameter of the type `u` that takes it
when `owned` holds and borrows it otherwise: a literal takes the type, and
another value that an implicit initializer converts is converted. -/
def TyEnv.listArgument (prog : Program) (env : TyEnv) (owned : Bool) (u : Ty) (r : TypedArg) : Expr :=
  let e := match untypedList r.1 with
    | some _ => (env.retype prog u r.1).1
    | none => ((converted? prog u r).getD (given u r)).1
  if owned then e else borrowedTransfer e

/-- The type `t`, or what the elements are of that lists or arrays in lists
of it hold. -/
def innermost : Ty → Ty
  | .list t | .array t _ => innermost t
  | t => t

/-- The call of the function `g` of `listFunctions` on lists of `t`, with
the type `u` of its result, where `rs` gives each argument, the type of its
parameter and whether the parameter owns it. `needs` says whether the
elements have what the function named `m` needs of them. -/
def TyEnv.listFunction (prog : Program) (env : TyEnv) (g m : Name) (t : Ty) (more : List Ty)
    (needs : Bool) (u : Ty) (rs : List (Bool × Ty × TypedArg)) : Expr × Option Ty :=
  if needs then
    (.call (functionName g ((t :: more).map Print.tyText))
      (rs.map fun (owned, u, r) => env.listArgument prog owned u r), some u)
  else
    let unproven := match innermost t with
      | .struct s => isArchetype prog s
      | _ => false
    (.call (unmetCallee unproven m) (rs.map fun (_, _, r) => borrowedTransfer r.1), some u)

/-- The operation `xs + ys` or `xs * n` on the inferred operands, whose left
one is a list, or, when `inPlace` holds, `xs += ys` or `xs *= n`: it copies
elements, and `*` destroys them too, which a type parameter must allow. -/
def TyEnv.listOperation (prog : Program) (env : TyEnv) (inPlace : Bool) (op : BinOp)
    (left right : TypedArg) : Option (Expr × Option Ty) := do
  let (_, some (.list t)) := left | none
  let copies := copyingOf prog t != .none && (op != .mul || !lacksBound prog (innermost t) "Deinitable")
  let u := if inPlace then .noneType else Ty.list t
  let run := fun (g m : Name) (owned : Bool) (v : Ty) =>
    some (env.listFunction prog g m t [] copies u [(false, .list t, left), (owned, v, right)])
  match op, inPlace with
  | .add, false => run "listSum" "__add__" true (.list t)
  | .add, true => run "listAdd" "__iadd__" true (.list t)
  | .mul, false => run "listProduct" "__mul__" false .int
  | .mul, true => run "listRepeat" "__imul__" false .int
  | _, _ => none

/-- The call `p.m(args)` of a method of a list or an array, of the type `pt`, that a
text of the library declares, on the inferred arguments. -/
def TyEnv.listMethodCall (prog : Program) (env : TyEnv) (pt : Option Ty) (p : Place) (m : Name)
    (args : Thunk (List TypedArg)) : Option (Expr × Option Ty) := do
  let self : TypedArg := (match p with | .transferred q => .transfer q | .deref _ e => (if m == "deinit_with" then e else .place p) | p => .place p, pt)
  let reads (_ : Unit) := args.get.any fun r => r.2 matches some (.fn (.cons _ .read ..) ..)
  if let some t@(.array ..) := pt then if m == "deinit_with" then
    return env.listFunction prog (if reads () then "arrayEachRead" else "arrayEach") m t [] true .noneType
      ((true, t, self) :: args.get.map fun r => (false, .unknown, r))
  let some (.list t) := pt | none
  match m with
  | "__add__" | "__mul__" | "__iadd__" | "__imul__" =>
    let op := if m == "__add__" || m == "__iadd__" then .add else .mul
    let (e, u) ← env.listOperation prog (m.startsWith "__i") op self (args.get.headD (.bool false, some .bool))
    let .call f (r :: rs) := e | none
    -- A wrong number of arguments fits no parameter of the one declaration.
    pure (.call f (r :: rs.take args.get.length ++ args.get.tail.map (·.1)), u)
  | "try_index" =>
    let rs := args.get
    let rs := if rs.length == 3 && rs.getLast?.any (·.1 matches .place (.var "None")) then rs.dropLast else rs
    let bounds := rs.length - 1
    env.listFunction prog "listFind" m t (List.replicate bounds .int) (equatable prog t) (.struct (optionalName "Int"))
      ((false, .list t, self) :: (rs.zip (t :: List.replicate bounds .int)).map fun (r, u) => (false, u, r))
  | "clear" | "shrink" => do
    guard (lacksBound prog t "Deinitable" && args.get.length == (if m == "clear" then 0 else 1))
    env.listFunction prog m m t [] false .noneType ((false, .list t, self) :: args.get.map fun r => (false, .int, r))
  | "deinit_with" =>
    env.listFunction prog (if reads () then "listEachRead" else "listEach") m t [] true .noneType
      ((true, .list t, self) :: args.get.map fun r => (false, .unknown, r))
  | _ => none

end MojoGrimoire.Parse
