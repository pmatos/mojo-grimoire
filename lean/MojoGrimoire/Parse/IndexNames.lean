import MojoGrimoire.Core.Closure
import MojoGrimoire.Parse.InputSource
import MojoGrimoire.Parse.TargetNames

/-!
Where `NAME(mlir_value=i)` is the number of the index `i` (#2505).

It is where `NAME` means `Int`, and a name means what the innermost declaration around it says. So this reads the
program from the outside in: the declarations of the file, those of a function, then the statements of a block, each of
which sees the names declared before it. A call whose name has no meaning here that tells stays as it is, and is read
with its scope (`MojoGrimoire.Comptime.namedIndexValue?`). What has to be known before the scopes are, such as the body of
a function with `@always_inline("builtin")`, is known by this.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- What a name stands for, as far as it may give `Int`: the type, a constant with parameters that sees the names `around`,
a struct with what `σ` says of its parameters, or anything else. -/
inductive NumberName where
  | int
  | family (ps : List CtParam) (e : Expr) (around : List (Name × NumberName))
  | struct (s : Name) (σ : List (Name × NumberName))
  | other

/-- Whether the name `f` is the one that the parser gives a type of one lane of `Int`, such as `Scalar[DType.int]`. -/
def namesIntLane (f : Name) : Bool := (VectorTy.ofName? f).any (·.ty == .num (.int .int))

/-- The parameters in brackets of the declaration `key` of the program `prog`. -/
def paramsInBrackets (prog : Program) (key : Name) : List CtParam :=
  ((prog.signatures.lookup key).map (·.params)).getD <|
    ((prog.generics.lookup key).getD []).map fun (x, bounds) => { name := x, bounds }

/-- The name `x` that holds its arguments in brackets, such as `Same[Int]`, as the name before them and these. -/
def applied? (x : Name) : Option (Name × Expr) :=
  (decodeInstance x).map fun (g, texts) => (g, .call indicesCall <| (texts.filter (· != "")).map fun text =>
    match text.splitOn "=" with
    | [y, v] => if y.contains '[' then .place (.var text) else keywordArg y (.place (.var v))
    | _ => .place (.var text))

/-- What the expression `e` stands for where the names `σ`, the innermost first, hide those of the file. `fuel` bounds the
constants on the way. -/
def numberName (prog : Program) : Nat → List (Name × NumberName) → Expr → NumberName
  | 0, _, _ => .other
  | n + 1, σ, e =>
    let read := numberName prog n
    let meaning (c : CtConst) (around : List (Name × NumberName)) : NumberName := match c.value with
      | some v => if c.sig.params.isEmpty then read around v else .family c.sig.params v around
      | none => .other
    let declared (owner : Option Name) (x : Name) := prog.constants.filter fun c => c.owner == owner && (c.name.splitOn ", ").contains x
    match e with
    | .place (.var x) => match σ.lookup x with
      | some m => m
      | none => match declared none x with
        | [c] => if c.name == x then meaning c [] else .other
        | _ :: _ => .other
        | [] =>
          if (findStruct prog x).any (!·.trait) then .struct x []
          else if prog.funs.any (·.name == x) || prog.structs.any (·.name == x) || prog.imported.contains x then .other
          else if x == "Int" || namesIntLane x then .int
          -- The parser keeps some names with their brackets as one.
          else match applied? x with
            | some (g, args) => read σ (.place (.index (.var g) args))
            | none => .other
    | .place (.field p k) =>
      if let some (k, args) := applied? k then read σ (.place (.index (.field p k) args)) else
      match read σ (.place p) with
      | .struct s given =>
        -- A constant that the struct does not declare may be that of a trait.
        let traits := (findStruct prog s).elim [] fun sd => boundNames prog (prog.structs.length + 1) sd.conformances
        match ((s :: traits).map fun owner => declared (some owner) k).find? (!·.isEmpty) with
        | some [c] => if c.name == k then meaning c [("Self", .struct s given)] else .other
        | _ => (given.lookup k).getD .other
      | _ => .other
    | .place (.index p i) =>
      let args := ((indices? i).getD [i]).map splitKeyword
      let plain := args.filter (·.1.isNone)
      let bound (ps : List CtParam) (around : List (Name × NumberName)) : List (Name × NumberName) :=
        let fits := ps.all (·.kind.byPosition)
        -- A default value sees the parameters before it.
        ps.zipIdx.foldl (init := []) fun before (q, k) =>
          let given := args.lookup (some q.name) <|> (if fits then (plain[k]?).map (·.2) else none)
          (bareName q.name, match given, q.default with
            | some e, _ => read σ e
            | none, some e => read (before ++ around) e
            | none, none => .other) :: before
      match read σ (.place p) with
      | .family ps v around => read (bound ps around ++ around) v
      | .struct s [] => .struct s (bound (paramsInBrackets prog s) [])
      | _ => .other
    | _ => .other

/-- How many constants a name may stand for, one through the other. Each may have several in its brackets. -/
def numberFuel : Nat := 20

/-- The expression `e`, where the names `σ` hide those of the file, with each call `NAME(mlir_value=i)` as the number of the
index `i` when `NAME` means `Int`. `fuel` bounds the calls and the clauses in each other. -/
def indexValuesIn (prog : Program) : Nat → List (Name × NumberName) → Expr → Option (Id Expr)
  | 0, _, _ => none
  | n + 1, σ, e =>
    let read (σ : List (Name × NumberName)) (e : Expr) : Expr := Expr.visit (m := Id) (indexValuesIn prog n σ) e
    let hidden (xs : List Name) := xs.map (bareName ·, NumberName.other)
    let value (callee : Place) (args : List Expr) : Option (Id Expr) :=
      match args.map splitKeyword with
      | [(some "mlir_value", i)] => if (numberName prog numberFuel σ (.place callee)) matches .int then some (.call mlirValueOf [read σ i]) else none
      | _ => none
    match e with
    | .call "$lambda" (body :: head) => (NestedHead.ofExprs? head).map fun h =>
      .call "$lambda" (read (hidden (h.params.map (·.name)) ++ σ) body :: head.map (read σ))
    | .call f [target, source, rest] =>
      if (loopBinding? f).isNone then none else
        some (.call f [target, read σ source, read (hidden (patternVars target) ++ σ) rest])
    | .call f args => value (.var f) args
    | .callValue _ (.place p) args => value p args
    | .method p m args => value (.field p m) args
    | _ => none

/-- What the statement `s` declares for those after it in its block, where the names `σ` hide those of the file. -/
def declaredNumbers (prog : Program) (σ : List (Name × NumberName)) (s : Stmt) : List (Name × NumberName) :=
  match s with
  | .decl x _ init => match constName? x, init with
    | some c, some e => match localFamily? e with
      | some (h, v) => [(c, .family h.brackets v σ)]
      | none => match c.splitOn ", " with
        | [c] => [(c, numberName prog numberFuel σ e)]
        | cs => cs.map (·, .other)
    | _, _ => [(x, .other)]
  | .refDecl x _ => [(x, .other)]
  | s => (s.nested?.map fun (h, _) => (h.name, NumberName.other)).toList

mutual
/-- The statement `s` with its expressions as `indexValuesIn` gives them, those in its blocks included. -/
def Stmt.indexValues (prog : Program) (σ : List (Name × NumberName)) : Stmt → Stmt
  | .ifElse c a b =>
    let inner := match (Stmt.ifElse c [] []).nested? with
      | some (h, _) => ((h.name :: h.brackets.map (·.name) ++ h.params.map (·.name)).map (bareName ·, NumberName.other)) ++ σ
      | none => σ
    .ifElse (Expr.visit (m := Id) (indexValuesIn prog 1000 σ) c) (Stmt.blockIndexValues prog inner a) (Stmt.blockIndexValues prog inner b)
  | .whileLoop c body => .whileLoop (Expr.visit (m := Id) (indexValuesIn prog 1000 σ) c) (Stmt.blockIndexValues prog σ body)
  | s => Stmt.visit (m := Id) (indexValuesIn prog 1000 σ) s

/-- The statements of a block, each where the names that those before it declare hide others. -/
def Stmt.blockIndexValues (prog : Program) (σ : List (Name × NumberName)) : List Stmt → List Stmt
  | [] => []
  | s :: rest => Stmt.indexValues prog σ s :: Stmt.blockIndexValues prog (declaredNumbers prog σ s ++ σ) rest
end

/-- The program `prog`, with the tokens `toks`, where each call `Int(mlir_value=i)` is the number of the index `i`, whatever
name of `Int` it has. -/
def withIndexValues (toks : List Token) (prog : Program) : Program :=
  if !toks.any (·.tok == .ident "mlir_value") then prog else
  let hidden (xs : List Name) := xs.map (bareName ·, NumberName.other)
  let value (σ : List (Name × NumberName)) (e : Expr) : Expr := Expr.visit (m := Id) (indexValuesIn prog 1000 σ) e
  -- The names of the struct `s` in its members: its parameters have none of their own there.
  let inside (s : Name) : List (Name × NumberName) :=
    let ps := paramsInBrackets prog s
    ("Self", if (findStruct prog s).any (!·.trait) then .struct s (hidden (ps.map (·.name))) else .other) :: hidden (ps.map (·.name))
  let inFun (owner : Option Name) (earlier : List FunDecl) (fd : FunDecl) : FunDecl :=
    let key := signatureKey owner fd.name (earlier.countP (·.name == fd.name))
    let names := (paramsInBrackets prog key).map (·.name) ++ fd.params.map (·.name)
    { fd with body := Stmt.blockIndexValues prog (hidden names ++ (owner.map inside).getD []) fd.body }
  let all (owner : Option Name) (fds : List FunDecl) := fds.zipIdx.map fun (fd, k) => inFun owner (fds.take k) fd
  let inSig (σ : List (Name × NumberName)) (sig : CtSig) : CtSig :=
    let σ := hidden (sig.params.map (·.name)) ++ σ
    { sig with params := sig.params.map fun p => { p with default := p.default.map (value σ) }, claims := sig.claims.map (value σ) }
  let ownerOf (key : Name) : List (Name × NumberName) := match key.splitOn "." with
    | [s, _] => inside s
    | _ => []
  { prog with
    funs := all none prog.funs
    structs := prog.structs.map fun sd =>
      let inits := all (some sd.name) (sd.replacedInits ++ sd.init.toList)
      { sd with
        methods := all (some sd.name) sd.methods
        replacedInits := inits.take sd.replacedInits.length
        init := sd.init.bind fun _ => inits.getLast?
        deinit := sd.deinit.map (Stmt.blockIndexValues prog (inside sd.name)) }
    constants := prog.constants.map fun c =>
      let around := (c.owner.map inside).getD []
      { c with sig := inSig around c.sig, value := c.value.map (value (hidden (c.sig.params.map (·.name)) ++ around)) }
    signatures := prog.signatures.map fun (key, sig) => (key, inSig (ownerOf key) sig)
    defaults := prog.defaults.map fun (key, ds) =>
      (key, ds.map fun (x, e) => (x, value (hidden ((paramsInBrackets prog key).map (·.name)) ++ ownerOf key) e)) }

end MojoGrimoire.Parse
