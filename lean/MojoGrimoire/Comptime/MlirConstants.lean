import MojoGrimoire.Comptime.EvaluatedCalls
import MojoGrimoire.Comptime.TypeExpressions
import MojoGrimoire.Comptime.TypeOf
import MojoGrimoire.Parse.MlirCalls

/-!
What inline MLIR is while the program is built (#2505).

A constant `` __mlir_attr.`3:index` `` and `n.__mlir_index__()` of a number `n` that is known are indices that are
known. An operation is none where it stands, only in a function that runs. Its attribute `value` takes what these and
the other constants give, but no parameter in brackets, whose value the declaration does not know, and nothing
that a function computes. `__mlir_attr[…]` joins texts with constants.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The text that the constant `v` is in a text of MLIR. A parameter in brackets of a declaration that is
checked for all its values stands as 0. -/
def pastedText (v : Expr) (t : Ty) : String :=
  match writtenIndex? v with
  | some n => s!"{n} : index"
  | none => if t == indexTy then "0 : index" else "#"

/-- The index that the parts `args` of a constant give together: the texts between backticks and the constants among
them. Nothing stands before a parameter. -/
def joinedConstant (r : Reader) (sc : Scope) (args : List Expr) : M Meaning := do
  let mut text := ""
  let mut parameter : Option Expr := none
  for a in args do
    match a with
    | .call f [.str s] => if f == mlirTextName then text := text ++ s; continue
    | _ => pure ()
    match ← r.meaning { sc with static := true } .unknown a with
    | .type t =>
      if t != indexTy then reject sc (.typeMismatch indexTy t)
      text := text ++ "index"
    | .value v t =>
      if (markIn? [v]).isSome then return .value v t
      if t != indexTy && t != .struct otherMlirName then reject sc (.typeMismatch indexTy t)
      if t == indexTy && (writtenIndex? v).isNone && parameter.isNone then
        if !(afterBlanks text.toList).isEmpty then reject sc (.unexpectedKeyword "text")
        parameter := some v
      text := text ++ pastedText v t
    | m => return m
  if let some v := parameter then return .value v indexTy
  match mlirAttribute text with
  | .index (some n) => pure (.value (indexConstant n) indexTy)
  | .malformed => reject sc (.unexpectedKeyword "text")
  | .outside => outside s!"the text of MLIR `{text}`"
  | _ => pure (.value (.call otherMlirName []) (.struct otherMlirName))

/-- The index of the number `v` of the type `t`, both known, if it is an integer: one whose value is not known yet stands
as itself. That of a vector of several lanes is an error where it is used. -/
def indexOfNumber (r : Reader) (sc : Scope) (v : Expr) (t : Ty) : M (Option Meaning) := do
  if (markIn? [v]).isSome then return some (.value v indexTy)
  if t.lanes?.isSome then return some (.value (.call machineIndexName [.call knownVectorIndex [v]]) indexTy)
  let .num (.int k) := t | return none
  if let some n := writtenInteger? v then return some (.value (indexConstant n) indexTy)
  if k == .int then return some (.value (.call machineIndexName [v]) indexTy)
  let .value v _ ← r.meaning sc .int (.call "Int" [v]) | return none
  pure (some (.value (.call machineIndexName [v]) indexTy))

/-- What the expression `e` of the machine's index is, when it is known: a constant index as it is written, the index of
a number, a text with parts, or the number of an index, `Int(mlir_value=i)`. -/
def mlirConstant? (r : Reader) (sc : Scope) (e : Expr) : M (Option Meaning) := do
  match e with
  | .call f args =>
    if f == mlirJoined then return some (← joinedConstant r sc args)
    if f == machineIndexName then
      if let some n := writtenIndex? e then return some (.value (indexConstant n) indexTy)
      let [a] := args | return none
      let .value v t ← r.meaning sc .int a | return none
      return ← indexOfNumber r sc v t
    if f == mlirValueOf then
      let [a] := args | reject sc (.noMatchingInit .int)
      let .value v t ← r.meaning sc .unknown a | reject sc (.noMatchingInit .int)
      if (markIn? [v]).isSome then return some (.value v .int)
      if t != indexTy then reject sc (.noMatchingInit .int)
      return match v with
        | .call _ [n] => some (.value (match writtenInteger? n with | some n => typed .int (.int n) | none => n) .int)
        | _ => none
    pure none
  | .method p "__mlir_index__" [] =>
    let n := match p with
      | .deref _ e => e
      | p => .place p
    if n matches .place (.var _) then if (← r.known sc (match n with | .place p => p | _ => p)).isNone then return none
    match ← caught (some <$> r.meaning sc .unknown n) fun _ => pure none with
    | some (.value v t) => indexOfNumber r sc v t
    | _ => pure none
  | _ => pure none

/-- What the expression `e` is when its form tells: the types of the fields of a type, or a constant of inline
MLIR. -/
def knownForm? (r : Reader) (sc : Scope) (t : Ty) (e : Expr) : M (Option Meaning) := do
  if let some m ← fieldTypes? r sc e then return some m
  let m ← mlirConstant? r sc e
  if let some (.value v u) := m then
    if u == indexTy && t != .unknown && t != indexTy && (markIn? [v]).isNone then reject sc (.typeMismatch t u)
  pure m

/-- Whether the compiler reduces the expression `e` where it stands: it reads no element and calls no function that runs. -/
def reducedThere (prog : Program) : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, e => match e with
    | .place p => plainPlace p
    | .method p _ [] => match p with
      | .deref _ e => reducedThere prog n e
      | p => plainPlace p
    | .unary _ a => reducedThere prog n a
    | .binary _ a b => reducedThere prog n a && reducedThere prog n b
    | .call f args => !(prog.funs.any fun fd => fd.name == f && !isEvaluated prog f) && args.all (reducedThere prog n)
    | _ => true
where
  /-- Whether the place `p` has no subscript. -/
  plainPlace : Place → Bool
    -- The type of a constant may have arguments in brackets.
    | .index (.var g) _ => (signature? prog g).isSome
    | .index .. => false
    | .field p _ | .transferred p => plainPlace p
    | _ => true

/-- What the running program has for the call `f(args)` of an evaluated function with operations on indices, when each
argument is known: the compiler puts the value of the body there. It is a constant for the rest of the text only when an
argument is an operation that is one. -/
def inlinedCall? (r : Reader) (sc : Scope) (f : Name) (args : List Expr) : M (Option Expr) := do
  let st ← get
  if st.source.decorators.isEmpty || st.checking || !isEvaluated st.source f then return none
  let some fd := findFun st.source f | return none
  if !(Stmt.blockCallNames fd.body).any fun g => (mlirCallee? g).isSome then return none
  let mut known := []
  for a in args do
    let (x, e) := splitKeyword a
    if !reducedThere st.source 100 e then return none
    let e := match foldedIndex? 100 e with
      | some (n, true) => indexConstant n
      | _ => e
    let .ok (.value v _, st) := (r.meaning { sc with static := true } .unknown e).run (← get) | return none
    if (writtenIndex? v <|> writtenInteger? v).isNone then return none
    set st
    known := known ++ [x.elim v (keywordArg · v)]
  let folded := args.any fun a => (foldedIndex? 100 (splitKeyword a).2).isSome && (writtenIndex? (splitKeyword a).2).isNone
  let kept (n : Int) : Expr := .call machineIndexName [.call (mlirInlined keptOperation) [.int (wrap n)]]
  let some v := evaluatedIn st.source 100 [] (.call f known) | return none
  if (Expr.callNames v).contains (mlirInlined failedOperation) then return some (.call mlirFailed [])
  if let some n := writtenIndex? v then
    return some (if folded then .call mlirFolded [.int n, .bool true, kept n] else kept n)
  if fd.result == .int then return (writtenSum? v).map fun n => .call mlirValueOf [kept n]
  pure none

/-- What the call `p.m(args)` is when `p` has the type `__mlir_type.index` as it is written, which has no members: in an
instance the type may stand for a parameter that has some. The index of a vector that a name stands for is that of a constant. -/
def indexMember? (r : Reader) (sc : Scope) (p : Place) (m : Name) (args : List Expr) : M (Option Expr) := do
  if m == "__mlir_index__" && args.isEmpty && !(p matches .deref ..) then
    let some (.value v t) ← r.known sc p | return none
    return if t.lanes?.isSome then some (.call machineIndexName [.call knownVectorIndex [v]]) else none
  let st ← get
  unless st.checking && args.isEmpty && (m == "copy" || m == "__getitem__") && (findStruct st.source otherMlirName).isSome do return none
  if (← typeOf sc (.place p)) != some indexTy then return none
  if m == "copy" then pure (some (.call mlirCopied [← r.expr sc (.place p)])) else some <$> erroneous sc (.notAList indexTy)

/-- Whether the value `v`, which is not known while its declaration is checked, is made of a parameter in brackets or of the
variable of a `comptime for`. Any other is known once the declaration runs. -/
def ofParameter (sc : Scope) (v : Expr) : M Bool := do
  let table := (← get).table
  let keyOf (v : Expr) : Option String := match v with
    | .call f [] => (table f).map (·.key)
    | .call _ [.call f []] => (table f).map (·.key)
    | _ => none
  let some key := keyOf v | return false
  let words := key.splitToList fun c => !(c.isAlphanum || c == '_' || c == '\'')
  return sc.names.any fun (x, m) => match m with
    | .value v _ => (keyOf v).any fun k => (k == x || k.startsWith (x ++ "'")) && words.contains k
    | _ => false

/-- Whether the expression `e` names a member of `Self` or of a type that a name stands for. -/
def ofOpenType (sc : Scope) (e : Expr) : Bool :=
  Expr.names "Self" e || sc.names.any fun (x, m) => m matches .type _ && Expr.names x e

/-- What the attribute `value` of an operation is, written `e`. -/
def valueAttribute (r : Reader) (sc : Scope) (e : Expr) : M Expr := do
  if (writtenIndex? e).isSome then return e
  let parameter := Expr.call mlirParameter []
  match ← r.meaning { sc with static := true } .unknown e with
  | .value v t =>
    if (markIn? [v]).isSome then pure v
    else if !reducedThere (← get).source 100 e || (Expr.callNames v).contains knownVectorIndex then pure parameter
    else if (writtenIndex? v).isSome then pure v
    else if t == indexTy then pure (if ofOpenType sc e || (← ofParameter sc v) then parameter else indexConstant 0)
    else pure v
  | _ => r.expr sc e

/-- Reads an operation of inline MLIR or a part of one, the call of `f` with `args`. -/
def mlirStep (r : Reader) (sc : Scope) (f : Name) (args : List Expr) : M Expr := do
  if f == mlirJoined then
    match ← joinedConstant r sc args with
    | .value v _ => return v
    | _ => return ← erroneous sc (.valueAsType "text")
  if f == mlirValueOf && sc.static then
    if let some (.value v _) ← mlirConstant? r sc (.call f args) then return v
  if let (true, [a]) := (f == mlirValueOf, args) then
    let operates := (Expr.callNames a).any fun g => (mlirCallee? g).isSome
    if let (false, some (n, _)) := (operates, foldedIndex? 100 a) then return .call "Int" [.int (wrap n)]
    let a ← r.expr sc a
    return match writtenIndex? a with
      | some n => .call "Int" [.int (wrap n)]
      | none => .call f [a]
  if (mlirCallee? f).isNone then return .call f (← args.mapM (r.expr sc))
  let args := args.map fun a => if a matches .call "$spread" _ then keywordArg "*" (.int 0) else a
  let marked := attributeOf?
  if f == mlirTextCallee then
    let mut texts := ""
    let mut rest := []
    let mut pasted := false
    let mut values : List (String × String) := []
    for a in args do
      match a with
      | .call g [.str s] => if g == mlirTextName then texts := texts ++ s else rest := rest ++ [← r.expr sc a]
      | .place (.var x) => match ← r.known sc (.var x) with
        | some (.value v t) =>
          if (texts.splitOn ("%{type_of(" ++ x ++ ")}")).length > 1 then return ← erroneous sc (.unexpectedKeyword "text")
          pasted := true
          values := (x, pastedText v t) :: values
        | _ => rest := rest ++ [← r.expr { sc with static := false } a]
      | a => rest := rest ++ [← r.expr { sc with static := false } a]
    let text := values.foldl (fun s (x, v) => s.replace ("%{" ++ x ++ "}") v) texts
    if sc.static then return ← erroneous sc (.valueAsType "__mlir_op")
    return .call f (.call mlirTextName [.str text] :: rest ++ if pasted then [.call (mlirAttributeName mlirPasted) [.bool true]] else [])
  let attributes := args.filterMap fun a => (marked a).map (·, a)
  if let some x := firstTwice (attributes.map (·.1)) then return ← erroneous sc (.unexpectedKeyword x)
  -- An operation with no call is a value of a type of its own.
  if sc.static && attributes.isEmpty && args == [.call mlirUncalled []] then return .call otherMlirName []
  if sc.static then for (_, a) in attributes do rejectUnknown r sc a
  let attributes ← attributes.mapM fun (x, a) => do match a with
    | .call g [e] =>
      if x == "" then return Expr.call g [e]
      return .call g [← if x == "value" then valueAttribute r sc e else r.expr { sc with static := false } e]
    | a => pure a
  if sc.static then
    if let some e := markIn? attributes then return e
    return ← erroneous sc (if attributes.any (marked · == some "") then .unexpectedKeyword "" else .valueAsType "__mlir_op")
  let made := Expr.call f (attributes ++ (← (args.filter fun a => (marked a).isNone).mapM (r.expr sc)))
  return match foldedIndex? 100 (.call f args) with
    | some (n, still) => .call mlirFolded [.int n, .bool still, made]
    | none => made

end MojoGrimoire.Comptime
