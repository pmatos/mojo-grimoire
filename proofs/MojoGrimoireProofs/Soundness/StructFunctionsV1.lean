import MojoGrimoireProofs.Soundness.StructInitializerV1

/-!
The first widening of `StructFunctions`. Calls may forward struct borrows
or use constructors with explicit initializers. This grammar retains the
original restrictions on scalar statements and list literals. Neither
inclusion depends on a program passing validation.
-/

namespace MojoGrimoire.Soundness
open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab

namespace StructFunctions.v1

/-- Fieldwise initialization or an explicit initializer of the fragment. -/
def constructorCall (prog : Program) (f : Name) : Bool :=
  f != "len" && (calleeMethod f).isNone && (findStruct prog f).any fun sd =>
    !sd.registerPassable && match sd.init with
    | none => sd.fieldwiseInit &&
        sd.fields.all fun d => d.2 == .int || d.2 == .bool || (d.2 matches .struct _)
    | some fd => eligible prog sd fd

/-- A constructor supplies the receiver. Its arguments correspond to the
remaining parameters. Fieldwise initialization takes no borrows. -/
def parameters (prog : Program) (f : Name) : List Param :=
  match findStruct prog f with
  | some sd => (sd.init.map (·.params.tail)).getD []
  | none => ((findCallee prog f).map (·.params)).getD []

mutual
/-- A scalar expression may call an ordinary function with borrowed
struct arguments or new struct values. -/
def expr (prog : Program) (P : List (Name × Ty)) : Expr → Bool
  | .int _ | .bool _ => true
  | .place (.var x) => (P.lookup x).isNone
  | .place p => readsField prog P p
  | .call f args => (P.lookup f).isNone && structFree prog f && arguments prog P args (parameters prog f)
  | .unary _ a => expr prog P a
  | .binary _ a b => expr prog P a && expr prog P b
  | _ => false

/-- A scalar or a construction. Only a read-only struct parameter can
also receive an existing struct borrow. -/
def argument (prog : Program) (P : List (Name × Ty)) : Expr → Bool
  | .call f args =>
    (P.lookup f).isNone && (structFree prog f || constructorCall prog f) &&
      arguments prog P args (parameters prog f)
  | e => expr prog P e

/-- Match each forwarded borrow against its own parameter position. -/
def arguments (prog : Program) (P : List (Name × Ty)) : List Expr → List Param → Bool
  | [], _ => true
  | a :: rest, params => (argument prog P a || (params.head?.any (structParam prog) && borrow prog P a)) &&
      arguments prog P rest params.tail
end

mutual
/-- The statements of the fragment, in a function of the program `prog`
whose list variables are `L` and whose struct parameters are `P`: those
of the fragment of list locals, with expressions of this fragment, none
of which names a list variable but as the argument of `len`, and no
declaration or assignment of a variable named like a struct parameter.
List literal elements retain the grammar of the list-local fragment. -/
def stmt (prog : Program) (L : List Name) (P : List (Name × Ty)) : Stmt → Bool
  | .pass => true
  | .expr (.call f args) => expr prog P (.call f args) && avoids prog L (.call f args)
  | .ret none => true
  | .ret (some e) => expr prog P e && avoids prog L e
  | .decl x t init =>
    (P.lookup x).isNone && if L.contains x then
      listInit prog t init && init.all (avoids prog L) && (listLiteralElems init).all (expr prog P)
    else (t == .int || t == .bool) && init.all fun e => expr prog P e && avoids prog L e
  | .assign (.var x) e => (P.lookup x).isNone && expr prog P e && avoids prog L e
  | .print args => args.all fun e => expr prog P e && avoids prog L e
  | .ifElse c yes no =>
    expr prog P c && avoids prog L c && block prog L P yes && block prog L P no
  | .whileLoop c body => expr prog P c && avoids prog L c && block prog L P body
  | _ => false

/-- A block of statements of the fragment. -/
def block (prog : Program) (L : List Name) (P : List (Name × Ty)) : List Stmt → Bool
  | [] => true
  | s :: rest => stmt prog L P s && block prog L P rest
end

/-- A function of the fragment: it takes scalar parameters and struct
parameters, none named like one of its list variables, returns `None`,
an `Int` or a `Bool`, has no origin, and its body is in the fragment's
grammar. -/
def function (prog : Program) (fd : FunDecl) : Bool :=
  let lists := listNamesBlock fd.body
  fd.params.all (fun prm => (scalarParam prm || structParam prog prm) && !lists.contains prm.name) &&
    (fd.result == .noneType || fd.result == .int || fd.result == .bool) && fd.origin.isNone &&
    block prog lists (structParams prog fd) fd.body

end StructFunctions.v1

/-- A program of functions that admit read-only struct parameters, beside
struct declarations with no destructor that elaborate to themselves. -/
def StructFunctions.v1 (prog : Program) : Prop :=
  (∀ sd ∈ prog.structs, declaresDestructor sd = false ∧ elabStruct prog sd = sd) ∧
    ∀ fd ∈ prog.funs, StructFunctions.v1.function prog fd = true

/-- Functions that can forward read-only struct borrows and construct
struct arguments with explicit initializers. -/
def StructFunctions : Program → Prop := StructFunctions.v1

namespace StructFunctions.v1

theorem constructorCall_of_fieldwise {prog f} (h : construction prog f = true) :
    constructorCall prog f = true := by
  simp only [construction, Bool.and_eq_true, Option.any_eq_true, Option.isNone_iff_eq_none] at h
  obtain ⟨⟨len, method⟩, sd, found, ⟨⟨⟨field, init⟩, reg⟩, tys⟩⟩ := h
  simp only [constructorCall, found, len, method, init, reg, field, Option.any_some, Bool.true_and]
  exact tys

theorem argument_of_expr {prog P e} (h : expr prog P e = true) : argument prog P e = true := by
  cases e <;> simp only [expr, argument, Bool.and_eq_true, Bool.or_eq_true] at * <;> grind

/-- The public fragment is the first widening. -/
theorem contains : ∀ prog, StructFunctions prog → StructFunctions.v1 prog :=
  fun _ h => h

end StructFunctions.v1

end MojoGrimoire.Soundness
