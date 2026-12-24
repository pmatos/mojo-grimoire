import MojoGrimoire.Elab.Origins
import MojoGrimoire.Check.Resolve

/-!
The statements that may raise (#1592).

In `try: body except: handler`, each statement of the body that may raise
keeps what the handler uses (`MojoGrimoire.Elab.RaiseEdges`), and so does one
of an `else` clause for the handler around the whole `try`.

Whether a statement may raise is judged from above: a call of a function
or method declared `raises`, `raise` itself, a call of a built-in
function that raises, a call of a function value whose type may raise, and
an operator, subscript or condition when some struct of the program declares
such a special method that may raise (`exprRaises`).
-/

namespace MojoGrimoire.Elab

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether a call of `f` may raise: `raise` itself, a function, method or
initializer declared `raises`, or an operation on a text that may
(`StringOp.raises`), such as a number read from it. Any other built-in
function returns. -/
def callRaises (prog : Program) (f : Name) : Bool :=
  if raisingCallee f then true else if f == catchCall || f == caughtCall then false else
  match findCallee prog f, calleeStruct prog f with
  | some fd, _ => fd.raises
  | none, some sd => sd.init.any (·.raises)
  | none, none => (stringOp f).any (·.raises (stringLiteralCall f))

/-- Whether a call of the method `m` may raise: some struct declares a
method `m` that raises, or `m` is a built-in one that does, the search of a
list, the next number of a `range` and the exchange of two elements. -/
def methodRaises (prog : Program) (m : Name) : Bool :=
  prog.structs.any (·.methods.any fun fd => fd.name == m && fd.raises) ||
    listMethodName m == "index" || m == "__next__" || m == "swap_elements"

/-- Whether a condition may raise: some struct declares a `__bool__` that does. -/
def conditionRaises (prog : Program) : Bool := methodRaises prog "__bool__"

/-- Whether a subscript may raise, or an attribute that a method answers: some
struct declares a `__getitem__` or a `__setitem__` that does, or a
`__getattr__` or a `__setattr__`. -/
def subscriptRaises (prog : Program) : Bool :=
  prog.structs.any (·.methods.any fun fd => fd.raises &&
    ((setterFor (baseName fd.name)).isSome || (getterFor (baseName fd.name)).isSome))

/-- Whether an operator may raise: some struct declares a special method
that does, other than those of a condition, a subscript, a loop or a `with`. -/
def operatorRaises (prog : Program) : Bool :=
  prog.structs.any (·.methods.any fun m => m.raises && m.name.startsWith "__" &&
    !["__bool__", "__getitem__", "__setitem__", "__getattr__", "__setattr__", "__iter__", "__next__", "__enter__", "__exit__"].contains
      (baseName m.name))

mutual
/-- Whether evaluating `e` may raise. -/
def exprRaises (prog : Program) : Expr → Bool
  | .call f args => callRaises prog f || exprsRaise prog args
  | .method p m args => methodRaises prog m || placeRaises prog p || exprsRaise prog args
  | .callValue t c args =>
    (match t with | .fn _ _ effect => effect == .mayRaise | _ => true) || exprRaises prog c || exprsRaise prog args
  | .unary _ a => operatorRaises prog || conditionRaises prog || exprRaises prog a
  | .withDrops a _ _ _ | .temp _ a => exprRaises prog a
  | .binary _ a b => operatorRaises prog || conditionRaises prog || exprRaises prog a || exprRaises prog b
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
  | .index b i => subscriptRaises prog || placeRaises prog b || exprRaises prog i
  | .deref _ e => exprRaises prog e
end

mutual
/-- Whether running the statement `s` may raise. -/
def stmtRaises (prog : Program) : Stmt → Bool
  | .decl _ _ e | .ret e => (e.map (exprRaises prog)).getD false
  | .refDecl _ e | .expr e | .discard e => exprRaises prog e
  | .assign p e => placeRaises prog p || exprRaises prog e
  | .print es => exprsRaise prog es
  | .ifElse c a b => conditionRaises prog || exprRaises prog c || blockRaises prog a || blockRaises prog b
  | .whileLoop c b => conditionRaises prog || exprRaises prog c || blockRaises prog b
  | .pass | .loopExit _ | .drop _ | .dropIfPresent _ => false

/-- Whether running one of `b` may raise. -/
def blockRaises (prog : Program) : List Stmt → Bool
  | [] => false
  | s :: b => stmtRaises prog s || blockRaises prog b
end

/-- The slot that the statement `s` drops, if it drops one. -/
def dropOf : Stmt → Option Place
  | .drop p | .dropIfPresent p => some p
  | _ => none

/-- Whether `s` destroys a value. -/
def isDrop : Stmt → Bool
  | .drop _ | .dropIfPresent _ => true
  | _ => false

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

end MojoGrimoire.Elab
