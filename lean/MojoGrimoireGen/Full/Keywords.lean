import MojoGrimoireGen.Full.Env
import MojoGrimoireGen.Checksum
import MojoGrimoire.Check.LibraryNames

/-!
The keyword arguments of the generator over the whole subset (#2046, #1740).

A program is generated with every argument by position. When it draws the
feature, one walk over the finished program names some of them: the last
arguments of a call, from a parameter drawn at random on, `f(1, b=2, a=x)`,
in an order of their own when the callee is the program's. The arguments are
then evaluated as they are written, and every later step goes by the
parameters. A statement reads no variable that it also changes or moves
(`MojoGrimoireGen.Full.Ctx`), so the order of the arguments never makes a
call invalid.

Some functions take a `/`, whose parameters before it no call names, or a
`*`, whose parameters after it every call does. A method that a trait
declares takes neither. A function of the library keeps the order of its
parameters, since the model leaves another one outside the subset where the
arguments have effects. A `print` may have a `sep`, and an `end`, which
breaks the line unless the next statement prints too: a checkpoint of the
checksum starts a line of its own.
-/

namespace MojoGrimoireGen.Full

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoireGen

/-- The parameters that the walk may name in a call: their names, the
markers among them, and whether the program declares them. -/
structure Named where
  names : List Name
  markers : Markers := {}
  own : Bool := true

/-- What the calls of a program may name: the parameters of its functions and
constructions, and of its methods. -/
structure Callees where
  calls : List (Name × Named)
  methods : List (Name × Named)

/-- The monad of the walk. -/
abbrev Naming := ReaderT Callees G

/-- Lifts a generator into `Naming`. -/
def draw {α : Type} (g : G α) : Naming α := fun _ => g

/-- The elements of `xs` in an order drawn uniformly. -/
def shuffled {α : Type} : List α → G (List α)
  | [] => pure []
  | x :: xs => do
    let ys ← shuffled xs
    let k ← below (ys.length + 1)
    pure (ys.take k ++ x :: ys.drop k)

/-- The parameters of the form among `forms` that takes `n` arguments, each by
position or by name, if there is one. -/
def libraryForm (forms : List (List Formal)) (n : Nat) : Option Named :=
  let fits (ps : List Formal) := n ≤ ps.length && (ps.take n).all (·.kind == .regular)
  (forms.find? fits).map fun ps => { names := ps.map (·.name), own := false }

/-- The functions of the library that a call names the parameters of. -/
def namedFunctions : List Name := ["len", "range", "Int"]

/-- The arguments `args` of a call of `callee?`, the last of them by keyword
half of the time, or as many as its markers ask for. -/
def nameArgs (callee? : Option Named) (args : List Expr) : G (List Expr) := do
  let some callee := callee? | pure args
  if args.isEmpty then return args
  let first := callee.markers.slash.getD 0
  let last := (callee.markers.star.getD args.length)
  let k ← if ← chance 1 2 then between first last else pure last
  let named := (callee.names.drop k).zipWith keywordArg (args.drop k)
  pure (args.take k ++ (← if callee.own then shuffled named else pure named))

/-- The function that `f` calls: `f1` for `f1[2, True]`. -/
def calleeName (f : Name) : Name := (f.takeWhile (· != '[')).toString

mutual
/-- The place `p` with some arguments of the calls in it named. -/
def namePlace : Place → Naming Place
  | .deref k e => do pure (.deref k (← nameExpr e))
  | .field p f => do pure (.field (← namePlace p) f)
  | .index p i => do pure (.index (← namePlace p) (← nameExpr i))
  | .transferred p => do pure (.transferred (← namePlace p))
  | p => pure p

/-- The expression `e` with some arguments of the calls in it named. -/
def nameExpr : Expr → Naming Expr
  | .place p => do pure (.place (← namePlace p))
  | .transfer p => do pure (.transfer (← namePlace p))
  | .copy p => do pure (.copy (← namePlace p))
  | .call f es => do
    let es ← nameExprs es
    let library := if namedFunctions.contains f then libraryForm (libraryFunction f) es.length else none
    pure (.call f (← draw (nameArgs ((← read).calls.lookup (calleeName f) <|> library) es)))
  | .method p m es => do
    let p ← namePlace p
    let es ← nameExprs es
    -- Only a list is appended to, and it does not name its argument as a text does.
    let library := if m == "append" then none else libraryForm (textParameters false m) es.length
    pure (.method p m (← draw (nameArgs ((← read).methods.lookup m <|> library) es)))
  | .unary op a => do pure (.unary op (← nameExpr a))
  | .binary op a b => do pure (.binary op (← nameExpr a) (← nameExpr b))
  | .list t es => do pure (.list t (← nameExprs es))
  | .listInit t es => do pure (.listInit t (← nameExprs es))
  | .callValue t c es => do
    let es ← nameExprs es
    let calls := (← read).calls
    let callee? := match c with
      | .place (.index (.var f) _) => calls.lookup f
      | _ => none
    pure (.callValue t c (← draw (nameArgs callee? es)))
  | e => pure e

/-- The expressions `es` with some arguments of the calls in them named. -/
def nameExprs : List Expr → Naming (List Expr)
  | [] => pure []
  | e :: es => do pure ((← nameExpr e) :: (← nameExprs es))
end

/-- Whether the next statement is a `print` that writes its line whatever
happens before, and no checkpoint. -/
def printsNext : List Stmt → Bool
  | .print args :: _ => args.length == 1 && args.all fun
    | .int _ | .str _ | .place (.var _) => true
    | _ => false
  | _ => false

/-- The values `args` of a `print`, sometimes with a `sep` or an `end`, or
both in either order. `joined` holds when the next statement ends the
line. -/
def layOut (joined : Bool) (args : List Expr) : G (List Expr) := do
  let sep? ← if ← chance 1 4 then some <$> pick ["", ", ", "-", "é"] "" else pure none
  let end? ← if ← chance 1 5 then some <$> pick (["!\n", "\n", ".\n\n"] ++ if joined then ["", " "] else []) "\n"
    else pure none
  if args.isEmpty then return args
  let given ← shuffled (sep?.toList.map ("sep", ·) ++ end?.toList.map ("end", ·))
  pure (args ++ given.map fun (x, s) => keywordArg x (.str s))

mutual
/-- The statement `s`, before the statements `rest`, with some arguments of
the calls in it named. -/
def nameStmt (rest : List Stmt) : Stmt → Naming Stmt
  | .decl x t (some e) => do pure (.decl x t (some (← nameExpr e)))
  | .refDecl x e => do pure (.refDecl x (← nameExpr e))
  | .assign p e => do pure (.assign (← namePlace p) (← nameExpr e))
  | .expr e => do pure (.expr (← nameExpr e))
  | .discard e => do pure (.discard (← nameExpr e))
  | .print es => do
    let es ← nameExprs es
    let checks := es matches [.str _, .place _] && es.getLast? == some (.place acc)
    pure (.print (← if checks then pure es else draw (layOut (printsNext rest) es)))
  | .ifElse c a b => do pure (.ifElse (← nameExpr c) (← nameBlock a) (← nameBlock b))
  -- The model has no keyword in the `range` of a `comptime for`.
  | .whileLoop (.call "$ctfor" es) b => do pure (.whileLoop (.call "$ctfor" es) (← nameBlock b))
  | .whileLoop c b => do pure (.whileLoop (← nameExpr c) (← nameBlock b))
  | .ret (some e) => do pure (.ret (some (← nameExpr e)))
  | s => pure s

/-- The statements `ss` with some arguments of the calls in them named. -/
def nameBlock : List Stmt → Naming (List Stmt)
  | [] => pure []
  | s :: ss => do
    let s ← nameStmt ss s
    pure (s :: (← nameBlock ss))
end

/-- The markers of a function of `n` parameters, or none. -/
def genMarkers (n : Nat) : G Markers := do
  let slash ← if ← chance 1 5 then some <$> between 1 n else pure none
  let star ← if slash != some n && (← chance 1 4) then some <$> between (slash.getD 0) (n - 1) else pure none
  pure { slash, star }

/-- The program `prog` with some of its arguments given by keyword. -/
def namedProgram (prog : Program) : G Program := do
  let markers ← prog.funs.filterMapM fun fd => do
    if fd.params.isEmpty then return none
    let m ← genMarkers fd.params.length
    pure (if m == {} then none else some (fd.name, m))
  let funs := prog.funs.map fun fd =>
    (fd.name, { names := fd.params.map (·.name), markers := (markers.lookup fd.name).getD {} : Named })
  let structs := (prog.structs.filter (!·.trait)).map fun sd =>
    (sd.name, { names := match sd.init with
      | some fd => (fd.params.drop 1).map (·.name)
      | none => sd.fields.map (·.1) : Named })
  let methods := (prog.structs.flatMap (·.methods)).map fun fd =>
    (fd.name, { names := (fd.params.map (·.name)).filter (· != "self") : Named })
  let callees : Callees := { calls := funs ++ structs, methods }
  let inFun (fd : FunDecl) : G FunDecl := do pure { fd with body := ← nameBlock fd.body callees }
  let structs ← prog.structs.mapM fun sd => do
    pure { sd with init := ← sd.init.mapM inFun, methods := ← sd.methods.mapM inFun }
  pure { prog with structs, funs := ← prog.funs.mapM inFun, markers }

end MojoGrimoireGen.Full
