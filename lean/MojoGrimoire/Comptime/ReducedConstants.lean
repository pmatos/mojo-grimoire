import MojoGrimoire.Comptime.EvaluatedCalls
import MojoGrimoire.Comptime.Names
import MojoGrimoire.Comptime.Norm

/-!
What an expression is where nothing may be computed (#2505).

The attribute `value` of an operation of inline MLIR must be a constant where the declaration that holds it is read. Its
normal form (`Norm`) tells, once each function with `@always_inline("builtin")` that it calls has been replaced by its
body: the methods and the initializers of a struct too, so that a field of a constant may be one. Any other call, a
parameter in brackets, and `//` of two `Int`s are unknown there, but `f() - f()` is 0. The constants that
`e` names stand for their own expressions.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- What an expression is there: a number, by its normal form, or a struct with its fields. -/
inductive Reduced where
  | number (n : Norm)
  | made (s : Name) (fields : List (Name × Reduced))

/-- What `x` is in a place of the type `t`. -/
def Reduced.placed (t : Ty) : Reduced → Reduced
  | .number n => .number (match t with
    | .num (.int k) => convertedNorm k.name n
    | _ => n)
  | x => x

/-- The integer type that the name `f` of a call converts to, that of a vector of one lane included. -/
def convertedKind? (f : Name) : Option IntKind :=
  IntKind.ofName? f <|> (VectorTy.ofName? f).bind fun v => match v.ty with
    | .num (.int k) => some k
    | _ => none

/-- The result of the operation `op` of inline MLIR on the numbers `a` and `b`. -/
def reducedOperation (op : String) (a b : Norm) : Norm :=
  match a.int?, b.int?, op with
  | some m, some n, _ => match indexResult .inlined op (wrap m) (wrap n) with
    | some r => .int (some .int) (.const (wrap r))
    | none => .other s!"index.{op}({a.key}, {b.key})"
  | _, _, "add" => binaryNorm .add a b
  | _, _, "sub" => binaryNorm .sub a b
  | _, _, "mul" => binaryNorm .mul a b
  | _, _, _ => .other s!"index.{op}({a.key}, {b.key})"

/-- What the expression `e` is in the scope `sc`, where the names `σ` of a body stand for what they are. `fuel` bounds the
calls and the depth. -/
def reduced (r : Reader) (fuel : Nat) (σ : List (Name × Reduced)) (sc : Scope) (e : Expr) : M Reduced :=
  match fuel with
  | 0 => pure (.number (.other (Print.exprText 0 e)))
  | n + 1 => do
    let sight ← sightOf sc
    let prog := sight.prog
    let within := reduced r n σ sc
    -- What `e` is by itself: a number whose value is unknown is one of its type.
    let leaf : M Reduced := do
      match ← caught (some <$> r.meaning { sc with static := true } .unknown e) fun _ => pure none with
      | some (.value v t) => pure (Reduced.placed t (.number (norm (← get).table false v)))
      | _ => pure (.number (.other (Print.exprText 0 e)))
    let around (fd : FunDecl) : Scope :=
      { sc with names := (sight.inside fd).names ++ sc.names.filter (·.1 == "Self") }
    let valueOf (fd : FunDecl) (g : Given) : M (Name × Reduced) := do
      return (g.name, ← if g.filled then reduced r n [] (around fd) g.value else within g.value)
    let body (fd : FunDecl) (σ : List (Name × Reduced)) : M Reduced := do
      let mut σ := σ
      let mut fields := []
      -- The body sees what is around the function, and not what is around the call.
      let sc := around fd
      for s in fd.body do
        match s with
        | .decl x t (some e) => σ := ((constName? x).getD x, .placed t (← reduced r n σ sc e)) :: σ
        | .assign (.field (.var _) k) e => fields := (k, ← reduced r n σ sc e) :: fields
        | .ret (some e) => return .placed fd.result (← reduced r n σ sc e)
        | _ => pure ()
      return match σ.lookup "Self" with
        | some (.made s _) => .made s fields
        | _ => .number (.other fd.name)
    -- A call of the evaluated declaration `fd` of the place `key`, by position, with the receiver before the arguments.
    let run (key : Name) (fd : FunDecl) (owner : List (Name × Reduced)) (args : List Reduced) : M Reduced :=
      if isEvaluated prog key && fd.params.length == args.length then
        body fd (owner ++ (fd.params.zip args).map fun (p, a) => (p.name, a.placed p.ty))
      else leaf
    let method (x : Reduced) (m : Name) (args : List Reduced) : M Reduced := do
      let .made s _ := x | leaf
      let some fd := (findStruct prog s).bind (·.methods.find? (·.name == m)) | leaf
      run (methodCallee s m) fd [("Self", .made s [])] (x :: args)
    match e with
    | .int _ | .num _ | .bool _ => pure (.number (plainNorm e))
    | .place (.var x) =>
      if let some x := σ.lookup x then return x
      match sc.names.lookup x with
      | some (.later _ t e names _ _) => .placed t <$> reduced r n [] { sc with names } e
      | some _ => leaf
      | none => match prog.constants.find? fun c => c.owner.isNone && c.name == x && c.sig.params.isEmpty with
        | some { value := some e, ty, .. } => .placed ty <$> reduced r n [] { sc with names := [] } e
        | _ => leaf
    | .place (.deref _ e) => within e
    | .place (.field p k) =>
      match p with
      | .index .. => leaf
      | p => match ← within (.place p) with
        | .made _ fields => match fields.lookup k with
          | some x => pure x
          | none => leaf
        | _ => leaf
    | .unary op a => match ← within a with
      | .number x => pure (.number (match op with
        | .cast (.int k) => convertedNorm k.name x
        | op => unaryNorm op x))
      | x => method x (unaryMethod op) []
    | .binary op a b => match op, ← within a, ← within b with
      | .and, .number x, .number y => pure (.number (match x.truth? with
        | some t => if t then y else x
        | none => .other s!"({x.key} and {y.key})"))
      | .or, .number x, .number y => pure (.number (match x.truth? with
        | some t => if t then x else y
        | none => .other s!"({x.key} or {y.key})"))
      | op, .number x, .number y => pure (.number (binaryNorm op x y))
      | op, x, y => method x (binaryMethod op) [y]
    | .method p "__mlir_index__" [] => match ← within (.place p) with
      | .number x => pure (.number (x.int?.elim (indexNorm x) fun k => .int (some .int) (.const (wrap k))))
      | _ => leaf
    | .call f args =>
      if let [c, a, b] := args then
        if f == condCall then
          let .number c ← within c | return ← leaf
          let (a, b) := (← within a, ← within b)
          return match c.truth?, a, b with
            | some c, a, b => if c then a else b
            | none, .number x, .number y => .number ((sameNorm? x y).getD (.other s!"({x.key} if {c.key} else {y.key})"))
            | _, a, _ => a
      if let some op := (mlirCallee? f).bind fun op => (op.dropPrefix? "index.").map (·.toString) then
        if let some (k, _) := foldedIndex? 100 e then return .number (.int (some .int) (.const k))
        if op == "constant" then
          return ← match args.find? (attributeOf? · == some "value") with
            | some (.call _ [v]) => within v
            | _ => leaf
        let [a, b] := args.filter fun a => (attributeOf? a).isNone | return ← leaf
        match ← within a, ← within b with
        | .number x, .number y => return .number (reducedOperation op x y)
        | _, _ => return ← leaf
      if let [a] := args then
        if turnsIndex f then if let .number x ← within a then return .number (indexNorm x)
        if let some k := convertedKind? f then if let .number x ← within a then return .number (convertedNorm k.name x)
      let owner := match σ.lookup f with
        | some (.made s _) => s
        | _ => f
      if let some sd := if owner == f && (sight.struct? f).map (·.1) != some f then none else findStruct prog owner then
        let some fd := sd.init | return ← leaf
        return ← run (methodCallee owner "__init__") fd [("Self", .made owner [])] (.made owner [] :: (← args.mapM within))
      if f == "Bool" then return .number (.other (Print.exprText 0 e))
      if let some (fd, given) := evaluatedFunction? sight e then
        return ← body fd (← given.mapM (valueOf fd))
      let some f := sight.function? f | return ← leaf
      match prog.funs.filter (·.name == f) with
      | [fd] => run f fd [] (← args.mapM within)
      | _ => leaf
    | .method p m args =>
      if let some (fd, given) := evaluatedFunction? sight e then
        return ← body fd (← given.mapM (valueOf fd))
      if p matches .index .. then return ← leaf
      match ← within (.place p), ← args.mapM within with
      | .number x, [.number y] =>
        match [BinOp.add, .sub, .mul, .bitAnd, .bitOr, .bitXor, .shiftLeft, .shiftRight].find? (binaryMethod · == m) with
        | some op => pure (.number (binaryNorm op x y))
        | none => leaf
      | x, ys => method x m ys
    | .callValue .. =>
      let some (fd, given) := evaluatedFunction? sight e | return ← leaf
      body fd (← given.mapM (valueOf fd))
    | _ => leaf

/-- The number that the expression `e` is in the scope `sc`, if it is a constant where nothing may be computed. -/
def reducedNumber? (r : Reader) (sc : Scope) (e : Expr) : M (Option Int) := do
  match (reduced r 100 [] sc e).run (← get) with
  | .ok (.number n, _) => pure n.int?
  | _ => pure none

end MojoGrimoire.Comptime
