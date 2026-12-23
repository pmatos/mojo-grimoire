import MojoGrimoire.Elab.Origins
import MojoGrimoire.Check.Resolve

/-!
The values that a handler keeps alive (#1592).

In `try: body except: handler`, a value that the handler uses is live in
the body for as long as the body may raise. Once the last statement of the
body that may raise is done, only the path that completes the body goes
on, and a value that only the handler uses dies there, right after that
statement and the values that it destroys (`tryEarly`).

Whether a statement may raise is judged from above: a call of a function
or method declared `raises`, `raise` itself, a call whose callee the
program does not declare, a call of a function value whose type may
raise, and an operator, subscript or condition when some struct of the
program declares a special method that may raise (`exprRaises`). A body
that leaves by `return`, `break` or `continue` after that point keeps
every such value to the end, as before.
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether a call of `f` may raise: `raise` itself, a function or
initializer declared `raises`, or a name the program does not declare. -/
def callRaises (prog : Program) (f : Name) : Bool :=
  f == "$raise" ||
  match findFun prog f, calleeStruct prog f with
  | some fd, _ => fd.raises
  | none, some sd => sd.init.any (·.raises)
  | none, none => true

/-- Whether a call of the method `m` may raise: some struct declares a
method `m` that raises, or none declares one. -/
def methodRaises (prog : Program) (m : Name) : Bool :=
  let ms := prog.structs.flatMap (·.methods) |>.filter (·.name == m)
  ms.isEmpty || ms.any (·.raises)

/-- Whether an operator, a subscript or a condition may call a special
method that raises: some struct declares one, other than those that only a
`with` calls. -/
def dunderRaises (prog : Program) : Bool :=
  prog.structs.any (·.methods.any fun m =>
    m.raises && m.name.startsWith "__" && !["__enter__", "__exit__"].contains (baseName m.name))

mutual
/-- Whether evaluating `e` may raise. -/
def exprRaises (prog : Program) : Expr → Bool
  | .call f args => callRaises prog f || exprsRaise prog args
  | .method p m args => methodRaises prog m || placeRaises prog p || exprsRaise prog args
  | .callValue t c args =>
    (match t with | .fn _ _ effect => effect == .mayRaise | _ => true) || exprRaises prog c || exprsRaise prog args
  | .unary _ a => dunderRaises prog || exprRaises prog a
  | .withDrops a _ _ _ | .temp _ a => exprRaises prog a
  | .binary _ a b => dunderRaises prog || exprRaises prog a || exprRaises prog b
  | .list _ es | .listInit _ es => exprsRaise prog es
  | .place p | .transfer p | .copy p => placeRaises prog p
  | .funRef _ | .int _ | .num _ | .bool _ | .str _ => false

/-- Whether evaluating one of `es` may raise. -/
def exprsRaise (prog : Program) : List Expr → Bool
  | [] => false
  | e :: es => exprRaises prog e || exprsRaise prog es

/-- Whether reaching the place `p` may raise. -/
def placeRaises (prog : Program) : Place → Bool
  | .var _ => false
  | .field b _ | .transferred b => placeRaises prog b
  | .index b i => dunderRaises prog || placeRaises prog b || exprRaises prog i
  | .deref _ e => exprRaises prog e
end

mutual
/-- Whether running the statement `s` may raise. -/
def stmtRaises (prog : Program) : Stmt → Bool
  | .decl _ _ e | .ret e => (e.map (exprRaises prog)).getD false
  | .refDecl _ e | .expr e | .discard e => exprRaises prog e
  | .assign p e => placeRaises prog p || exprRaises prog e
  | .print es => exprsRaise prog es
  | .ifElse c a b => dunderRaises prog || exprRaises prog c || blockRaises prog a || blockRaises prog b
  | .whileLoop c b => dunderRaises prog || exprRaises prog c || blockRaises prog b
  | .pass | .loopExit _ | .drop _ | .dropIfPresent _ => false

/-- Whether running one of `b` may raise. -/
def blockRaises (prog : Program) : List Stmt → Bool
  | [] => false
  | s :: b => stmtRaises prog s || blockRaises prog b
end

/-- Whether one of `b`, at any depth, leaves by `return`, `break` or
`continue`. -/
def blockLeaves : List Stmt → Bool
  | [] => false
  | s :: b => (match s with
      | .ret _ | .loopExit _ => true
      | .ifElse _ x y => blockLeaves x || blockLeaves y
      | .whileLoop _ x => blockLeaves x
      | _ => false) || blockLeaves b

/-- Whether `s` destroys a value. -/
def isDrop : Stmt → Bool
  | .drop _ | .dropIfPresent _ => true
  | _ => false

/-- The explicit body `b` of a `try`, with the slots among `keep`, which
only its handler uses, owned ones in the order of `owned`, destroyed right after the last statement of `b`
that may raise and the drops that follow it, and the slots so destroyed.
None dies early when `b` leaves after that point, or has an `else`
clause, whose body must stay the only statement of `b`. -/
def tryEarly (prog : Program) (owned keep : List Place) (b : List Stmt) : List Stmt × List Place :=
  let k := b.length - (b.reverse.findIdx? (stmtRaises prog)).getD b.length
  let j := k + ((b.drop k).takeWhile isDrop).length
  let rest := b.drop j
  let early := if blockLeaves rest || b.any (· matches .ifElse (.call "$success" []) .. | .ifElse (.call "$leaving" []) ..) then [] else
    owned.filter fun q => keep.contains q && !(stmtsNames rest).contains (rootOf q)
  (b.take j ++ drops owned early (fun _ => true) ++ rest, early)

/-- The statement `s`, where it is a `try`, with the values among `keep`
spared from the drops that start its handler: a `finally` around it still
uses them when the handler leaves (#1593). -/
def spareFor (keep : List Place) : Stmt → Stmt
  | .ifElse (.call "$try" []) a b =>
    .ifElse (.call "$try" []) a
      ((b.takeWhile isDrop).filter (fun | .dropIfPresent p => !keep.contains p | _ => true) ++
        b.dropWhile isDrop)
  | s => s

/-- `spareFor` reads only which slots `keep` holds, not their order. -/
theorem spareFor_congr {K K' : List Place} (h : ∀ d, K.contains d = K'.contains d) :
    spareFor K = spareFor K' := by
  funext s
  simp only [spareFor, h]

/-- `tryEarly` reads only which slots `keep` holds, not their order. -/
theorem tryEarly_congr (prog : Program) (owned : List Place) {K K' : List Place}
    (h : ∀ d, K.contains d = K'.contains d) (b : List Stmt) :
    tryEarly prog owned K b = tryEarly prog owned K' b := by
  simp only [tryEarly, h]

end MojoGrimoire.Elab
