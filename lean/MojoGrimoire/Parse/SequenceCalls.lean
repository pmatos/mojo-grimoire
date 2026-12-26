import MojoGrimoire.Parse.Hashing
import MojoGrimoire.Parse.OverloadCalls
import MojoGrimoire.Parse.ArrayCalls
import MojoGrimoire.Parse.ListCalls
import MojoGrimoire.Parse.ViewCalls

/-!
Calls of a list's or an array's methods that inference rewrites: a call of
a getter or of `unsafe_get` that is a subscript, and the name of a method
whose overload its arguments select. Split from `MojoGrimoire.Parse.Overloads`.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- An index whose bounds the program checks only at run time. A
constant selected by `defer` stands as the one element of an `Int`
literal, so it remains a subscript with the same element reference.
An array's named getter defers every constant (#912). A list's
`unsafe_get` defers only negative constants (#998). -/
def runtimeIndex (i : Expr) (defer : Int → Bool := fun _ => true) : Expr :=
  if (constInt i).any defer then .list .int [i] else i

/-- The index `i` with any literal of one `Int` around it taken off: Mojo
makes a literal `[e]` passed where an `Int` is expected the `Int` `e`. -/
def unwrapIntLiteral : Expr → Expr
  | .list .int [a] => unwrapIntLiteral a
  | e => e

/-- The call `p.m(raw)` on a value of type `pt`, whose result has the type
`res`, with its arguments inferred against its signature (`args`), or with
no type expected (`typed`), where the names of `env` are in scope. The
subscript `p[i]` is a call `p.__getitem__(i)` of a list's getter with one
argument, so it is checked and run as the subscript (#427). A list's
`p.unsafe_get(i)` is that subscript too, a reference to the element, when
its index, once a literal of one `Int` around it is taken off
(`unwrapIntLiteral`), is an `Int`. For a constant below zero the
ordinary subscript would report `negativeIndex`, so its bounds are
checked only at run time (`runtimeIndex`, #910, #998). On an
array, the getter, whose index an `Int` must be, is the subscript of its
index read at run time (`runtimeIndex`, #912). An array's `unsafe_get`,
named `arrayGetName`, stays a call, whose index the compiler passes by reference
(`MojoGrimoire.Check.arrayMethod`), with its arguments inferred with no
type expected, as its parameter takes any `Indexer`, which no list
literal converts to. A getter's index of another integer type is converted (`intIndex`).
The same holds for `concat` and `extend` except for a list literal,
which its parameter types. A call that takes a value into a hasher is one of
`hashingCall`. Any other call stays as it is. Each call infers
its arguments once, so nested calls take time linear in their depth. -/
def listSubscript (prog : Program) (env : TyEnv) (typed : Thunk (List (Expr × Option Ty)))
    (pt : Option Ty) (p : Place) (m : Name) (res : Option Ty) (raw : List Expr)
    (args : Thunk (List Expr)) : Expr × Option Ty :=
  if let some r := hashingCall prog (placeValue p, pt) m (env.retype prog) typed then r else
  if let some r := env.listMethodCall prog pt p m typed <|> env.viewMethodCall prog pt p m typed then r else
  if let some r := (match pt with | some (.array t n) => env.arrayMethodCall prog t n p m typed | _ => none) then r else
  let call := fun (as : List Expr) => (Expr.method p m as, res)
  match pt, m, concatLength m with
  | some (.list _), "__getitem__", _ | some (.array ..), "__getitem__", _
  | some (.listIter _ (.view _)), "__getitem__", _ => match args.get with
    | [i] =>
      let i := intIndex .int (i, (typed.get.head?).bind (·.2))
      (.place (.index p (if pt matches some (.array ..) then runtimeIndex i else i)), res)
    | as => call as
  | some (.list _), "unsafe_get", _ => match args.get with
    | [i] =>
      let k := unwrapIntLiteral i
      if env.leafTy prog k == some .int then
        (.place (.index p (runtimeIndex k (fun n => wrap n < 0))), res)
      else call [i]
    | as => call as
  -- A view takes an index of any integer type.
  | some (.listIter _ (.view _)), "unsafe_get", _ => match typed.get with
    | [(i, t)] =>
      let k := intIndex .int (unwrapIntLiteral i, t)
      if env.leafTy prog k == some .int || t matches some (.num (.int _)) then (.place (.index p (runtimeIndex k (fun n => wrap n < 0))), res) else call [i]
    | as => call (as.map (·.1))
  | some (.array ..), _, some _ => match raw with
    | [.list ..] => call args.get
    | _ => call (typed.get.map (·.1))
  | some (.list t), _, _ =>
    -- A list of views whose types name their origins takes such views (#1820).
    let held := t matches .listIter _ (.held ..)
    if listMethodName m == "extend" && !(raw matches [.list ..]) then
      call (typed.get.map fun r => (if held then given (.list t) r else r).1)
    else
      let es := if (sliced m).isSome then args.get else literalsInTurn prog (env.refResult prog) raw args.get
      if m == "index" then (env.indexCall prog p es, res) else call es
  | _, _, _ => if genericIndexArg pt m then call (typed.get.map (intIndex .int)) else call args.get

/-- The name of the method `m` called on a value of type `pt` with the
arguments `args`, inferred as `typed`: a call of an array's `concat` whose
argument is an array of `j` elements, or a list literal of `j` elements,
whose type inference may not tell with no type expected, is named with `j`
(`concatName`), as the signature of the call depends on it, and a call of
an array's `unsafe_get` is named `arrayGetName`, as it gives a reference
where a list's `unsafe_get` that stays a call gives a copy (#912). A call of `extend` with an array
records its length for the span parameter, and one with a view is told apart too, as is a method of a view that is
given a list (`takenAsList`). An `Int` on a list of `Int`s
selects the scalar overload. A literal takes the list parameter's type
and other calls use that signature to diagnose misfits (#907). A slice records which parts have type `None`
(`sliceName`, #1225). -/
def sequenceMethodName (pt : Option Ty) (m : Name) (args : List Expr)
    (typed : Thunk (List (Expr × Option Ty))) : Name :=
  match pt, m, args with
  | some (.list _), "extend", [.list ..] => m
  | some (.list t), "extend", [_] => match typed.get with
    | [(_, some (.array _ j))] => s!"extend${j}"
    | [(_, some (.listIter _ (.view _)))] => "extend$view"
    | [(_, some .int)] => if t == .int then "extend$int" else m
    | _ => m
  | some (.array ..), "concat", [.list _ es] => concatName es.length
  | some (.array ..), "concat", [_] => match typed.get with
    | [(_, some (.array _ j))] => concatName j
    | _ => m
  | some (.array ..), "unsafe_get", _ => arrayGetName
  | some (.listIter _ (.view _)), _, [a] =>
    if ["copy_from", "__eq__", "__ne__"].contains m && takenAsList a (typed.get.head?.bind (·.2)) then
      m ++ "$list"
    else sliceName m (Thunk.mk fun _ => typed.get.map (·.2))
  | _, _, _ => sliceName m (Thunk.mk fun _ => typed.get.map (·.2))

end MojoGrimoire.Parse
