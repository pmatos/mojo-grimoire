import Std.Data.HashSet
import MojoGrimoire.Check.Folded

/-!
Which bodies the flow phase looks at, in a program of several files (#1817).

The errors that need the paths of a body, a variable without a value and a
missing return, are looked for in every body of the main file, and
otherwise only in what those bodies can reach. A call reaches a function,
one of its overloads, or an initializer, unless a constant test rules out
the branch or the operand that holds it. A call after a `return` still
counts, and so does one in a loop that never starts. A function reaches what
the default values of its parameters call, also when a call gives those
parameters. A value or a parameter of a struct reaches its destructor and the
methods that its traits require, copying included, but no other initializer. A function that is only
imported, or that only an unreached one or an unused constant of another file
calls, is not looked at.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- What a body reaches: a function or a construction by the name that calls
it, the methods of a name, of each struct that has values, or the values of
a struct. -/
inductive Reached where
  | callee (f : Name)
  | method (m : Name)
  | value (s : Name)
  deriving BEq, Hashable

/-- The structs whose values a value of the type `t` holds, after
`tail`; of `Optional[S]`, `S` too. -/
def Ty.reaches (tail : List Reached) : Ty → List Reached
  | .struct s =>
    if s.contains '[' then
      ((s.splitToList ("[], =".contains ·)).filter (!·.isEmpty)).map .value ++ tail
    else .value s :: tail
  | .list t | .listIter t _ | .array t _ => Ty.reaches tail t
  | _ => tail

mutual
/-- What evaluating the expression `e` reaches, before `tail`. -/
def Expr.reaches : Expr → List Reached → List Reached
  | .int _, tail | .num _, tail | .bool _, tail | .str _, tail => tail
  | .place p, tail | .transfer p, tail | .copy p, tail => Place.reaches p tail
  | .call f es, tail => .callee f :: Expr.listReaches es tail
  | .method p m es, tail => .method m :: Place.reaches p (Expr.listReaches es tail)
  | .unary _ a, tail | .withDrops a _ _ _, tail | .temp _ a, tail => Expr.reaches a tail
  | .binary op a b, tail =>
    let ruledOut := match op with
      | .and => (Expr.folding a).test == some false
      | .or => (Expr.folding a).test == some true
      | _ => false
    Expr.reaches a (if ruledOut then tail else Expr.reaches b tail)
  | .list t es, tail | .listInit t es, tail => Ty.reaches (Expr.listReaches es tail) t
  | .funRef f, tail => .callee f :: tail
  | .callValue _ c es, tail => Expr.reaches c (Expr.listReaches es tail)

/-- What evaluating the expressions `es` reaches, before `tail`. -/
def Expr.listReaches : List Expr → List Reached → List Reached
  | [], tail => tail
  | e :: es, tail => Expr.reaches e (Expr.listReaches es tail)

/-- What locating the place `p` reaches, before `tail`. The name of a struct,
in a call of a static method, reaches what a value of it does. -/
def Place.reaches : Place → List Reached → List Reached
  | .var x, tail => .value x :: tail
  | .field p _, tail | .transferred p, tail => Place.reaches p tail
  | .index p i, tail => Place.reaches p (Expr.reaches i tail)
  | .deref _ e, tail => Expr.reaches e tail
end

mutual
/-- What the statement `s` reaches, before `tail`. -/
def Stmt.reaches : Stmt → List Reached → List Reached
  | .pass, tail | .loopExit _, tail | .drop _, tail | .dropIfPresent _, tail => tail
  | .decl _ t e, tail => Ty.reaches (match e with
    | some e => Expr.reaches e tail
    | none => tail) t
  | .refDecl _ e, tail | .expr e, tail | .discard e, tail => Expr.reaches e tail
  | .assign p e, tail => Place.reaches p (Expr.reaches e tail)
  | .print es, tail => Expr.listReaches es tail
  | .ret (some e), tail => Expr.reaches e tail
  | .ret none, tail => tail
  | .ifElse c a b, tail =>
    let test := (Expr.folding c).test
    let tail := if test == some true then tail else Stmt.listReaches b tail
    Expr.reaches c (if test == some false then tail else Stmt.listReaches a tail)
  | .whileLoop c b, tail =>
    Expr.reaches c (Stmt.listReaches b tail)

/-- What the statements `b` reach, before `tail`. -/
def Stmt.listReaches : List Stmt → List Reached → List Reached
  | [], tail => tail
  | s :: b, tail => Stmt.reaches s (Stmt.listReaches b tail)
end

/-- What the function `fd` reaches: its body, and the values that it takes
and gives. -/
def FunDecl.reaches (fd : FunDecl) : List Reached :=
  Stmt.listReaches fd.body (fd.params.foldr (fun p tail => Ty.reaches tail p.ty) (Ty.reaches [] fd.result))

/-- The bodies that `r` leads to, each with its place and what it reaches,
and what `r` reaches at once. A struct that conforms to a trait has its
methods with a name of the language's own, or of a trait of the program,
reached by its values. A method is reached once its name is called and its
struct has values, by what `seen` holds; one of a trait needs only the
call. -/
def Reached.bodies (prog : Program) (seen : Reached → Bool) : Reached → List (Name × List Reached) × List Reached
  | .callee f =>
    -- A generic function is checked once, whatever the instance.
    match prog.funs.filter fun fd => fd.name == f || fd.name == (f.splitOn "[").headD f with
    | [] =>
      if let some (s, m, _) := calleeMethod f then
        (prog.structs.flatMap fun sd => (sd.methods.filter fun fd => sd.name == s && fd.name == m).map fun fd =>
          (methodCallee s m, FunDecl.reaches fd), [.value s])
      else
      match prog.structs.find? (·.name == baseName f) with
      | none => ([], [])
      | some sd =>
        let inits := (sd.init.toList ++ sd.methods).filter fun fd =>
          initName fd.name && (if f == sd.name then fd.name == "__init__" else fd.name == "__init__" ++ (f.drop sd.name.length).toString)
        (inits.map fun fd => (methodCallee sd.name fd.name, FunDecl.reaches fd), [.value sd.name])
    | fds => (fds.map fun fd => (fd.name, FunDecl.reaches fd), [])
  | .method m =>
    let structs := prog.structs.filter fun sd => sd.trait || sd.archetype || seen (.value sd.name)
    (structs.flatMap fun sd => (sd.methods.filter (·.name == m)).map fun fd =>
      (methodCallee sd.name m, FunDecl.reaches fd), [])
  | .value s =>
    match prog.structs.find? (·.name == heldStruct s) with
    | none => ([], [])
    | some sd =>
      let required := prog.structs.flatMap fun t => if t.trait then t.methods.map (·.name) else []
      let implied (fd : FunDecl) : Bool :=
        fd.name == copyInitName || fd.name == moveInitName || seen (.method fd.name) ||
          (!initName fd.name && !sd.conformances.isEmpty &&
            (fd.name.startsWith "__" || ["write_to", "write_repr_to", "write_string"].contains (baseName fd.name) ||
              required.contains (baseName fd.name)))
      let deinit := sd.deinit.toList.map fun b => (methodCallee sd.name "__deinit__", Stmt.listReaches b [])
      (deinit ++ (sd.methods.filter implied).map fun fd => (methodCallee sd.name fd.name, FunDecl.reaches fd),
        sd.fields.foldr (fun (_, t) tail => Ty.reaches tail t) [])

/-- The places of the bodies reached from `todo`, after those of `found`;
`seen` holds what has been followed, and `more` what the body at a place
reaches beyond what it holds. -/
def reachedFrom (prog : Program) (more : Name → List Reached) :
    Nat → List Reached → Std.HashSet Reached → Std.HashSet Name → Std.HashSet Name
  | 0, _, _, found => found
  | _ + 1, [], _, found => found
  | n + 1, r :: todo, seen, found =>
    if seen.contains r then reachedFrom prog more n todo seen found
    else
      let (bodies, values) := r.bodies prog seen.contains
      let new := bodies.filter (!found.contains ·.1)
      reachedFrom prog more n (new.flatMap (fun (w, rs) => rs ++ more w) ++ values ++ todo) (seen.insert r)
        (found.insertMany (new.map (·.1)))

/-- The program that the flow phase checks: `prog`, with each body of
another file that the main file does not reach replaced by one with no
error; and whether the body at a place is kept. A program of one file is
unchanged. `unchosen` holds what the branches that a `comptime if` does not
choose hold, and the default values of parameters, by the places of the bodies
they belong to: what they reach counts. -/
def flowPart (prog : Program) (unchosen : List (Name × List Stmt) := []) : Program × (Name → Bool) :=
  if prog.mark.isEmpty then (prog, fun _ => true)
  else
    let other := isImported prog.mark
    let roots := (prog.funs.filter (!other ·.name)).flatMap FunDecl.reaches ++
      (prog.structs.filter (!other ·.name)).flatMap fun sd =>
        (sd.init.toList ++ sd.methods).flatMap FunDecl.reaches ++
          (sd.deinit.map (Stmt.listReaches · [])).getD [] ++ [.value sd.name]
    let roots := (unchosen.filter (!other ·.1)).flatMap (Stmt.listReaches ·.2 []) ++ roots
    let more (w : Name) := (unchosen.filter (·.1 == w)).flatMap (Stmt.listReaches ·.2 [])
    let found := reachedFrom prog more 10000000 roots {} {}
    let kept (w owner : Name) : Bool := !other owner || found.contains w
    let endless : List Stmt := [.whileLoop (.bool true) [.pass]]
    let cut (w owner : Name) (fd : FunDecl) : FunDecl := if kept w owner then fd else { fd with body := endless }
    let structs := prog.structs.map fun sd =>
      if !other sd.name then sd
      else { sd with
        init := sd.init.map fun fd => cut (methodCallee sd.name "__init__") sd.name fd
        deinit := sd.deinit.map fun b => if kept (methodCallee sd.name "__deinit__") sd.name then b else endless
        methods := sd.methods.map fun fd => cut (methodCallee sd.name fd.name) sd.name fd }
    let reached : Program := { prog with funs := prog.funs.map fun fd => cut fd.name fd.name fd, structs }
    (reached.indexed, fun w => !other w || found.contains w)

end MojoGrimoire.Check
