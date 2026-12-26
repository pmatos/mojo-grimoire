import MojoGrimoire.Parse.WriteTargets

/-!
When a field of a subscript that is read late is read (#1599).

In `s[i].f`, where `s` is a struct with a getter and a setter, the getter is
called when the operation reads its operands, as for `s[i]` itself: after
every operand is evaluated, the ones on the right included. What the getter
gives is then held in a temporary, whose field the operation reads.

So in `add(s[i].f, g())` the call of `g` comes before that of the getter. The
statement that holds the operation evaluates its operands first, each call in
a hidden variable, as it does for a conversion that waits for them
(`TyEnv.waits`), and the operation then finds nothing else to run. An element
of a list in such a field is located at once, and so is an operand of
its own operation: `s[i].f[g()]` calls `g` first.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether the place `p` is a field, at any depth, of a subscript read late. -/
def TyEnv.lateField (prog : Program) (env : TyEnv) : Place → Bool
  | .field (.index q i) _ => lateBase prog env q (getterOf i)
  | .field p _ => env.lateField prog p
  | _ => false

/-- Whether the place `p` is a subscript read late or a field of one, so that a
getter gives what holds the part of `p` that is read. -/
def TyEnv.lateRead (prog : Program) (env : TyEnv) : Place → Bool
  | .index q i => lateBase prog env q (getterOf i)
  | p => env.lateField prog p

/-- Whether the place `p` lies in the value that a call gives, which nothing
can change. -/
def TyEnv.ofValue (prog : Program) (env : TyEnv) : Place → Bool
  | .var _ => false
  | .field p _ | .index p _ => env.ofValue prog p
  | .deref _ e => !env.refResult prog (inferExpr prog env .unknown e).1
  | .transferred _ => true

/-- Whether the getter of `q[i]` returns a reference that nothing may change through, while
the struct has a setter: a change of a part of `q[i]` then changes a copy (#1599). -/
def TyEnv.copiedReference (prog : Program) (env : TyEnv) (q : Place) (i : Expr) : Bool :=
  getsReference prog env q i && setsSubscript prog env (.index q i) &&
    !env.mutableAt prog (.method q (getterOf i) (indexValues i))

/-- Whether a change of a part of the place `p` is a change of a copy, which a
setter then stores: `p` is a subscript read late whose getter returns no
reference, or one that may not change (`TyEnv.copiedReference`), or a field of one, at any depth. -/
def TyEnv.storedBack (prog : Program) (env : TyEnv) : Place → Bool
  | .index q i => lateBase prog env q (getterOf i) && !(env.placeTy prog q).any (·.isNum) &&
      !env.ofValue prog q && (!getsReference prog env q i || env.copiedReference prog q i)
  | .field p _ => env.storedBack prog p
  | _ => false

/-- Whether the place `p` is a part of a subscript read late that is changed
in a copy (`storedBack`): a field, or a subscript that is itself read late. -/
def TyEnv.partOfLate (prog : Program) (env : TyEnv) : Place → Bool
  | .field p _ => env.storedBack prog p
  | .index q i => env.storedBack prog q && lateBase prog env q (getterOf i)
  | _ => false

/-- The subscript, in the place `p`, of a value that a call gives, when a change of `p` would
change a copy of it, which its setter would store, with its type: a setter changes no value of a call. -/
def TyEnv.copiedOfValue? (prog : Program) (env : TyEnv) : Place → Option (Place × Ty)
  | .field p@(.index q i) _ => do
    guard (env.ofValue prog q && getsReference prog env q i && setsSubscript prog env p)
    return (p, ← (inferExpr prog env .unknown (.place p)).2)
  | .field p _ => env.copiedOfValue? prog p
  | _ => none

/-- Whether the place `p` is an element of a list, an array or a dictionary that a
subscript read late gives, which nothing can assign to (#2047). -/
def TyEnv.elementOfLate (prog : Program) (env : TyEnv) : Place → Bool
  | .index q _ => readsLate prog && env.storedBack prog q &&
      (inferExpr prog env .unknown (.place q)).2.any fun t => t matches .list _ | .array .. || isDictTy t
  | _ => false

/-- Whether a value that is assigned to the place `p` is made before `p` is
located: `p` is changed in a copy (`partOfLate`), or it is a field of a
subscript read late whose getter returns a reference. -/
def TyEnv.locatedLast (prog : Program) (env : TyEnv) (p : Place) : Bool :=
  readsLate prog && (env.partOfLate prog p || env.lateField prog p && !env.ofValue prog p)

/-- Whether the place `p` is a subscript that a setter writes, whose index is
itself read late: after a value that is assigned to `p` is made. One that the
getter takes as a `ref` is found for it first, before that value (#1770). -/
def TyEnv.lateIndex (prog : Program) (env : TyEnv) : Place → Bool
  | .index q i =>
    readsLate prog && (indexValues i).any (fun | .place p => env.lateRead prog p | _ => false) &&
      setsSubscript prog env (.index q i) &&
      (declaredMethod prog (env.placeTy prog q) (getterOf i)).all fun (_, fd) => (otherParam fd).all (·.conv != .ref)
  | _ => false

/-- Whether the operand `e` is a field of a subscript read late, a subscript
read late of what another gives, or a literal with one of these among its
elements, at any depth. -/
def TyEnv.latePart (prog : Program) (env : TyEnv) : Expr → Bool
  | .place (.index q i) => lateBase prog env q (getterOf i) && env.lateRead prog q
  | .place p => env.lateField prog p
  | .list .unknown es => es.attach.any fun ⟨e, _⟩ => env.latePart prog e
  | .call "$tuple" es => es.attach.any fun ⟨e, _⟩ => env.latePart prog e
  | _ => false

/-- Whether the place `p` runs nothing when it is located, but for the getter
of a subscript when `late` lets that wait. -/
def TyEnv.settled (prog : Program) (env : TyEnv) (late : Bool := false) : Place → Bool
  | .var _ => true
  | .field p _ | .transferred p => env.settled prog late p
  | .index p i =>
    let waits := late && lateBase prog env p (getterOf i)
    env.settled prog waits p &&
      (fixedIndex i || (indexValues i).all fun i => (constInt i).isSome || i matches .place (.var _)) &&
      (!getterSubscript prog env (.index p i) || waits)
  | .deref .. => false

/-- Whether the argument `e` does nothing before the call that takes it: it
is a constant, or a place that the call reads. -/
def TyEnv.inert (prog : Program) (env : TyEnv) (late : Bool := false) : Expr → Bool
  | .place p | .transfer p => env.settled prog late p
  | .str _ | .funRef _ => true
  | .call f es => if isBoundIndices f then es.attach.all fun ⟨e, _⟩ => env.inert prog late e else constantArg (.call f es)
  | e => constantArg e

/-- Whether one of the operands `es` is a field of a subscript read late
(`latePart`), whose getter waits for an operand after it that does something. -/
def TyEnv.gettersWait (prog : Program) (env : TyEnv) (es : List Expr) : Bool :=
  readsLate prog && es.zipIdx.any fun (e, i) =>
    env.latePart prog e && (es.drop (i + 1)).any (!env.inert prog (late := true) ·)

/-- Whether the index `i` of the place `p` is evaluated before a getter that
locates `p` is called: `p` is itself a subscript read late or a field of one,
and `i` does something. -/
def TyEnv.indexFirst (prog : Program) (env : TyEnv) (p : Place) (i : Expr) : Bool :=
  readsLate prog && env.lateRead prog p && !env.inert prog (late := true) i

/-- The parameters that take the operands of the call `e`, when it is the call
of a function or a method that has a signature. -/
def TyEnv.operandParams (prog : Program) (env : TyEnv) (e : Expr) : List Param :=
  match e, (inferExpr prog env .unknown e).1 with
  | .method .., .call f _ => ((callSig prog f).toOption.map (·.params.tail)).getD []
  | _, .call f _ => ((callSig prog f).toOption.map (·.params)).getD []
  | _, .method p m es => ((env.placeTy prog p).bind fun t =>
      (methodSig prog t m es.length).toOption.map (·.params)).getD []
  | _, _ => []

/-- Whether the literal of the elements `es` reads a place besides a field of a
subscript read late. It reads its elements in their order, but such a field
only after all the others, though its getter is called in its turn. -/
def TyEnv.mixedElems (prog : Program) (env : TyEnv) (es : List Expr) : Bool :=
  readsLate prog && es.any (env.latePart prog ·) && es.any fun
    | .place p | .transfer p => !env.lateField prog p
    | _ => false

/-- Whether the tuple literal of the elements `es` reads one of them after it
calls the getter of a field of a subscript read late: it calls every such
getter in its turn, and reads the fields once all the others are read. -/
def TyEnv.mixedTuple (prog : Program) (env : TyEnv) (es : List Expr) : Bool :=
  readsLate prog &&
    ((es.dropWhile fun e => match e with | .place p => !env.lateField prog p | _ => true).drop 1).any (!constantArg ·)

/-- Whether the operand `e` is a literal that `mixedElems` tells. -/
def TyEnv.mixedLiteral (prog : Program) (env : TyEnv) : Expr → Bool
  | .list .unknown es => env.mixedElems prog es
  | _ => false

/-- For each of the operands `es` of the call `e` that stand before the last
one with a field of a subscript read late, or the last one that `kept` tells,
whether it is read in the step in which the getters are called: a copy into a
`var` parameter, a literal, or such a subscript itself. That step takes the
operands in their order. -/
def TyEnv.loadedFirst (prog : Program) (env : TyEnv) (e : Expr) (es : List Expr) (kept : List Bool := []) :
    List Bool :=
  if !readsLate prog then [] else
  let rest := ((es.zipIdx.reverse.dropWhile fun (a, i) => !env.latePart prog a && !kept.getD i false).tail.map
    (·.1)).reverse
  if rest.isEmpty then [] else
  let prms := env.operandParams prog e
  rest.zipIdx.map fun (a, i) => match a with
    | .place p => prms[i]?.any (·.conv == .owned) || !env.lateField prog p &&
        ((inferExpr prog env .unknown a).1 matches .call ..)
    | .list .unknown (_ :: _) => !constantArg a
    | _ => false

/-- Whether an operand of the call `e` among `es` is read before the getter of
another is called (`loadedFirst`, `mixedLiteral`). -/
def TyEnv.loadsWait (prog : Program) (env : TyEnv) (e : Expr) (es : List Expr) : Bool :=
  (env.loadedFirst prog e es).any id || es.any (env.mixedLiteral prog ·)

end MojoGrimoire.Parse
