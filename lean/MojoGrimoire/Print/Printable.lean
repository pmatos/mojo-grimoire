import MojoGrimoire.Core.Program

/-!
Which programs the printer writes so that they parse back
(`MojoGrimoire.Print.Source`): those with no construct that only elaboration
inserts.
-/

namespace MojoGrimoire.Print

open MojoGrimoire.Core

mutual
/-- Whether a place holds no construct that only elaboration inserts. -/
def placePrintable : Place → Bool
  | .var _ => true
  | .field p _ | .transferred p => placePrintable p
  | .index p i => placePrintable p && exprPrintable i
  | .deref _ e => exprPrintable e

/-- Whether an expression holds no construct that only elaboration
inserts, `withDrops` or `temp`. -/
def exprPrintable : Expr → Bool
  | .int _ | .num _ | .bool _ | .str _ => true
  | .place p | .transfer p | .copy p => placePrintable p
  | .call _ args | .list _ args | .listInit _ args => argsPrintable args
  | .method p _ args => placePrintable p && argsPrintable args
  | .unary _ a => exprPrintable a
  | .binary _ a b => exprPrintable a && exprPrintable b
  | .funRef _ => true
  | .callValue _ c args => exprPrintable c && argsPrintable args
  | .withDrops .. | .temp .. => false

/-- Whether expressions hold no construct that only elaboration inserts. -/
def argsPrintable : List Expr → Bool
  | [] => true
  | e :: es => exprPrintable e && argsPrintable es
end

mutual
/-- Whether a statement holds no construct that only elaboration inserts,
`drop` or `dropIfPresent`. -/
def stmtPrintable : Stmt → Bool
  | .pass => true
  | .decl _ _ init => init.all exprPrintable
  | .refDecl _ e | .expr e | .discard e | .ret (some e) => exprPrintable e
  | .assign p e => placePrintable p && exprPrintable e
  | .print args => argsPrintable args
  | .ifElse c a b => exprPrintable c && blockPrintable a && blockPrintable b
  | .whileLoop c body => exprPrintable c && blockPrintable body
  | .ret none | .loopExit _ => true
  | .drop _ | .dropIfPresent _ => false

/-- Whether statements hold no construct that only elaboration inserts. -/
def blockPrintable : List Stmt → Bool
  | [] => true
  | s :: rest => stmtPrintable s && blockPrintable rest
end

/-- Whether a function holds no construct that only elaboration inserts. -/
def FunDecl.printable (fd : FunDecl) : Bool := blockPrintable fd.body

/-- Whether a program holds no construct that only elaboration inserts:
the precondition of the printer, with the others its doc lists. -/
def _root_.MojoGrimoire.Core.Program.printable (prog : Program) : Bool :=
  prog.funs.all FunDecl.printable &&
  prog.structs.all fun sd =>
    (sd.init.toList ++ sd.replacedInits ++ sd.methods).all FunDecl.printable &&
    sd.deinit.all blockPrintable

end MojoGrimoire.Print
