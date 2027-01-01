import MojoGrimoire.Comptime.ReducedConstants
import MojoGrimoire.Comptime.TypeExpressions
import MojoGrimoire.Comptime.TypeOf
import MojoGrimoire.Parse.MlirCalls

/-!
What inline MLIR is while the program is built (#2505).

A constant `` __mlir_attr.`3:index` `` and `n.__mlir_index__()` of a number `n` that is known are indices that are
known. An operation is none where it stands, only in a function that runs. Its attribute `value` takes what is a constant
where nothing is computed (`MojoGrimoire.Comptime.reducedNumber?`). `__mlir_attr[…]` joins texts with constants.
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

/-- The value of the expression `e` of compile-time code, if it is a number, a truth value or an index that is known. -/
def knownNumber? (r : Reader) (sc : Scope) (e : Expr) : M (Option Expr) := do
  let .ok (.value v _, st) := (r.meaning { sc with static := true } .unknown e).run (← get) | return none
  if (writtenIndex? v <|> writtenInteger? v).isNone && !(v matches .bool _) then return none
  set st
  return some v

/-- Whether the place `p` has no subscript but the arguments of a constant in brackets. -/
def plainPlace (prog : Program) : Place → Bool
  | .index (.var g) _ => (signature? prog g).isSome
  | .index .. => false
  | .field p _ | .transferred p => plainPlace prog p
  | _ => true

/-- The expression `e` of a running function with the value of each constant that it names, at most `fuel` levels deep. An
operation on indices stands there only as the constant that it is: any other runs. -/
def withKnownNumbers (r : Reader) (sc : Scope) (fuel : Nat) (e : Expr) : M Expr :=
  match fuel with
  | 0 => pure e
  | n + 1 => do
    let within := withKnownNumbers r sc n
    match e with
    | .place p => if plainPlace (← get).source p then return (← knownNumber? r sc e).getD e else return e
    | .unary op a => return .unary op (← within a)
    | .binary op a b => return .binary op (← within a) (← within b)
    | .method p "__mlir_index__" [] =>
      return .method (.deref "$ref0" (← within (match p with | .deref _ e => e | p => .place p))) "__mlir_index__" []
    | .method p m args => return .method p m (← args.mapM within)
    | .call f args =>
      if f == ctValueCall then return (← knownNumber? r sc (args.headD e)).getD e
      if (mlirCallee? f).isSome then return match foldedIndex? 100 e with
        | some (k, true) => indexConstant k
        | _ => .place (.var "$running")
      return .call f (← args.mapM within)
    | e => return e

/-- Whether the function `fd`, whose body sees `v`, has an operation on indices, or calls one that has, at most `fuel`
calls away. -/
def operatesOnIndices (v : Sight) : Nat → FunDecl → Bool
  | 0, _ => false
  | n + 1, fd => (Stmt.blockCallNames fd.body).any fun g => (mlirCallee? g).isSome ||
    ((v.prog.funs ++ v.prog.structs.flatMap (·.methods)).filter fun fd =>
      some fd.name == v.function? ((nameParts g).elim g (·.1)) || namedValue fd.name == g).any fun fd =>
        operatesOnIndices (v.inside fd) n fd

/-- The name `f` with the values and types that `brackets` give, if all of them are known. -/
def withKnownBrackets (r : Reader) (sc : Scope) (f : Name) (brackets : List BracketArg) : M (Option Name) := do
  if brackets.isEmpty then return some f
  let mut texts := []
  for (x, e) in brackets do
    let text ← match ← knownNumber? r sc e with
      | some v => pure (Print.exprText 0 ((writtenInteger? v).elim v .int))
      | none =>
        -- A type is known too, and has no number.
        let .type t ← r.meaning { sc with static := true } .unknown e | return none
        pure (Print.tyText t)
    texts := texts ++ [x.elim "" (· ++ "=") ++ text]
  return some s!"{f}[{", ".intercalate texts}]"

/-- What the running program has for the call `e` of an evaluated function with operations on indices, when each
argument is known: the compiler puts the value of the body there. An argument in brackets always is. One in parentheses
is when it is made of numbers that are written and of constants, with operators that are no calls (`writtenNumber?`). The value
is a constant for the rest of the text only when an argument is an operation that is one. `owner` is a struct that `e` names
as the program does, whatever its name is in the scope. -/
def inlinedCall? (r : Reader) (sc : Scope) (e : Expr) (owner : Option Name := none) : M (Option Expr) := do
  let prog := (← get).source
  if prog.decorators.isEmpty || (← get).checking then return none
  let sight ← sightOf sc
  let sight := { sight with names := sight.names.filter fun (x, _) => some x != owner }
  let some (fd, _) := evaluatedFunction? sight e | return none
  if !operatesOnIndices (sight.inside fd) 100 fd then return none
  let (e, given, args) := match e with
    | .callValue _ (.place (.index (.var f) i)) args => (Expr.call f args, indexArgs i, args)
    | .call f args => match nameParts f with
      | some (g, [.brackets given]) => (.call g args, given, args)
      | _ => (e, [], args)
    | .method _ _ args => (e, [], args)
    | _ => (e, [], [])
  let known ← withKnownNumbers r sc 100 e
  let some known ← (match known with
    | .call f args => do return (← withKnownBrackets r sc f given).map (.call · args)
    | e => return some e) | return none
  let some v := evaluatedIn sight 100 [] known | return none
  if (Expr.callNames v).contains (mlirInlined failedOperation) then return some (.call mlirFailed [])
  let some n := writtenSum? (indexNumber v) <|> writtenSum? v | return none
  let kept : Expr := .call machineIndexName [.call (mlirInlined keptOperation) [.int (wrap n)]]
  if fd.result == .int then return some (.call mlirValueOf [kept])
  if fd.result != indexTy then return none
  let folded := args.any fun a => (foldedIndex? 100 (splitKeyword a).2).isSome && (writtenIndex? (splitKeyword a).2).isNone
  return some (if folded then .call mlirFolded [.int n, .bool true, kept] else kept)

/-- The method `m` with the brackets `brackets` of the type that `p` names, called with `args`, as the running program has
it when it is an evaluated function on known arguments (`inlinedCall?`). -/
def inlinedMethod? (r : Reader) (sc : Scope) (p : Place) (m : Name) (brackets : List BracketArg) (args : List Expr) :
    M (Option Expr) := do
  let st ← get
  if st.source.decorators.isEmpty || st.checking then return none
  if !st.source.structs.any (·.methods.any (·.name == m)) then return none
  let some (.type (.struct x)) ← r.known sc p | return none
  let (s, params) := (st.structs.lookup x).getD (x, [])
  let given := params.filterMap fun (y, v) => match v with
    | .value v _ => some (some y, v)
    | _ => none
  let some s ← withKnownBrackets r sc s given | return none
  let some m ← withKnownBrackets r sc m brackets | return none
  inlinedCall? r sc (.method (.var s) m args) s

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

/-- What the attribute `value` of an operation is, written `e`. The pass that checks the declaration tells whether it is a
constant there (`reducedNumber?`). The value is known in the program that runs. -/
def valueAttribute (r : Reader) (sc : Scope) (e : Expr) : M Expr := do
  if (writtenIndex? e).isSome then return e
  match ← r.meaning { sc with static := true } .unknown e with
  | .value v t =>
    if (markIn? [v]).isSome || t != indexTy || (writtenIndex? v).isSome && !(← get).checking then return v
    return ((← reducedNumber? r sc e).map indexConstant).getD (.call mlirParameter [])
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

/-- The call `p(mlir_value=e)` where `p` is a type of the library: only `Int` takes an index so, by any of its names. What the
program declares under such a name is none (`known`). -/
def namedIndexValue? (r : Reader) (sc : Scope) (p : Place) (args : List Expr) : M (Option Expr) := do
  let [a] := args | return none
  let (some "mlir_value", e) := splitKeyword a | return none
  let (t, other) : Ty × Bool := match ← r.known sc p, p with
    | some (.type t), _ => (t, t == .bool || isOptionalTy t || isTupleTy t)
    | none, .var f => ((((NumTy.ofName? f).map Ty.num) <|> (VectorTy.ofName? f).map VectorTy.ty).getD .unknown, ["Bool", "Optional", "Tuple"].contains f)
    | _, _ => (.unknown, false)
  if t == .int then return some (← mlirStep r sc mlirValueOf [e])
  if other || t matches .num _ then return some (.call mlirNoValue [← r.expr sc e])
  return none

/-- What the call `e` is when it makes a number of an index (`namedIndexValue?`) or is known (`inlinedCall?`). -/
def indexCall? (r : Reader) (sc : Scope) (e : Expr) : M (Option Expr) := do
  let value ← match e with
    | .call f args => namedIndexValue? r sc (.var f) args
    | .callValue _ (.place p) args => namedIndexValue? r sc p args
    | _ => return none
  if value.isSome then return value else inlinedCall? r sc e

end MojoGrimoire.Comptime
