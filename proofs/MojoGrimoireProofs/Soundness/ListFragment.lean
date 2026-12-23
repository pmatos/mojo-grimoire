import MojoGrimoire.Soundness.Statement

/-!
The first version of the fragment of functions with list locals,
`ListFunctions.v1`; `ListFunctions` is now its second version (module
`ListFragmentV2`). A function of the fragment
may declare locals of type `List[Int]` and `List[Bool]`, each from a
literal of scalar elements, or `List[u]()`, and read each through `len`.
Its statements are otherwise those of the scalar fragment.

A list variable may appear only where the proof covers it: as the one
argument of the standard library's `len`, which a call of `len` runs when
the program declares no function of that name. The function's list
variables are the names that its list declarations declare
(`listNamesBlock`). No parameter or scalar declaration has such a name,
and no other use of a variable in an expression names one (`avoids`).

The program may declare structs, as one of scalar functions may: none
declares a destructor, elaboration leaves each as it is, and no call in a
function body, the elements of a literal included, runs code of a struct.
-/

namespace MojoGrimoire.Soundness

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab

mutual
/-- Whether the expression `e`, a scalar expression or a literal of them,
names none of the variables `L` but as the one argument of the standard
library's `len`, in the program `prog`. It says nothing of any other
expression, such as `xs[i]` or `xs^`: the grammar that uses it excludes
them (`listStmt`). -/
def avoids (prog : Program) (L : List Name) : Expr → Bool
  | .place (.var x) => !L.contains x
  | .call f args => (f == "len" && (findCallee prog "len").isNone && args matches [.place (.var _)]) ||
      avoidsList prog L args
  | .unary _ a => avoids prog L a
  | .binary _ a b => avoids prog L a && avoids prog L b
  | .list _ es => avoidsList prog L es
  | _ => true

/-- Whether each of the expressions `es` avoids the variables `L`. -/
def avoidsList (prog : Program) (L : List Name) : List Expr → Bool
  | [] => true
  | e :: es => avoids prog L e && avoidsList prog L es
end

/-- Each of a list of expressions avoids the variables `L` when the list
does. -/
theorem avoidsList_eq_all (prog : Program) (L : List Name) (es : List Expr) :
    avoidsList prog L es = es.all (avoids prog L) := by
  induction es with
  | nil => rfl
  | cons e rest ih => simp [avoidsList, ih]

/-- The initializer of a list declaration of the type `t` in the
fragment: a literal of the type `List[u]`, with `u` an `Int` or a `Bool`,
of scalar elements whose calls run no code of a struct of the program
`prog` (`callsFree`), or none for `List[u]()`. -/
def listInit (prog : Program) : Ty → Option Expr → Bool
  | .list u, some (.list (.list u') es) =>
    (u == .int || u == .bool) && u' == u && es.all fun e => scalarExpr e && callsFree prog e
  | _, _ => false

mutual
/-- The statements of the fragment, in a function of the program `prog`
whose list variables are `L`: those of the scalar fragment, whose expressions avoid `L`, and
the declarations of the list variables. -/
def listStmt (prog : Program) (L : List Name) : Stmt → Bool
  | .pass => true
  | .expr (.call f args) => scalarExpr (.call f args) && avoids prog L (.call f args)
  | .ret none => true
  | .ret (some e) => scalarExpr e && avoids prog L e
  | .decl x t init =>
    if L.contains x then listInit prog t init && init.all (avoids prog L)
    else (t == .int || t == .bool) && init.all fun e => scalarExpr e && avoids prog L e
  | .assign (.var _) e => scalarExpr e && avoids prog L e
  | .print args => args.all fun e => scalarExpr e && avoids prog L e
  | .ifElse c yes no => scalarExpr c && avoids prog L c && listBlock prog L yes && listBlock prog L no
  | .whileLoop c body => scalarExpr c && avoids prog L c && listBlock prog L body
  | _ => false

/-- A block of statements of the fragment. -/
def listBlock (prog : Program) (L : List Name) : List Stmt → Bool
  | [] => true
  | s :: rest => listStmt prog L s && listBlock prog L rest
end

mutual
/-- The names that the list declarations of the statement `s` declare. -/
def listNames : Stmt → List Name
  | .decl x (.list _) _ => [x]
  | .ifElse _ yes no => listNamesBlock yes ++ listNamesBlock no
  | .whileLoop _ body => listNamesBlock body
  | _ => []

/-- The names that the list declarations of the block `b` declare. -/
def listNamesBlock : List Stmt → List Name
  | [] => []
  | s :: rest => listNames s ++ listNamesBlock rest
end

/-- A function of the fragment: it takes scalar parameters, none named
like one of its list variables, returns `None`, an `Int` or a `Bool`, has
no origin, and its body is in the fragment's grammar. -/
def listFun (prog : Program) (fd : FunDecl) : Bool :=
  fd.params.all (fun prm => scalarParam prm && !(listNamesBlock fd.body).contains prm.name) &&
    (fd.result == .noneType || fd.result == .int || fd.result == .bool) && fd.origin.isNone &&
    listBlock prog (listNamesBlock fd.body) fd.body

/-- The first version of `ListFunctions`: a program whose functions are
all functions of the fragment, in any number, beside structs that declare
no destructor and that elaboration leaves as they are, as in a program of
scalar functions. No call in a function body runs code of a struct
(`blockFree`, and `listInit` for the elements of a literal). -/
def ListFunctions.v1 (prog : Program) : Prop :=
  (∀ sd ∈ prog.structs, declaresDestructor sd = false ∧ elabStruct prog sd = sd) ∧
    ∀ fd ∈ prog.funs, listFun prog fd = true ∧ blockFree prog fd.body = true

/-- A function of the fragment takes scalar parameters, none named like
one of its list variables, returns no reference and has a body in the
fragment's grammar. -/
theorem listFun_parts {prog : Program} {fd : FunDecl} (h : listFun prog fd = true) :
    (∀ prm ∈ fd.params, scalarParam prm = true) ∧
    (∀ prm ∈ fd.params, prm.name ∉ listNamesBlock fd.body) ∧ fd.origin = none ∧
    listBlock prog (listNamesBlock fd.body) fd.body = true := by
  simp only [listFun, Bool.and_eq_true, List.all_eq_true, Option.isNone_iff_eq_none,
    Bool.not_eq_true'] at h
  refine ⟨fun prm mem => (h.1.1.1 prm mem).1, fun prm mem inL => ?_, h.1.2, h.2⟩
  have out := (h.1.1.1 prm mem).2
  simp [inL] at out

/-- The initializer of a list declaration of the fragment is a literal of
the declared type `List[u]`, with `u` an `Int` or a `Bool`, of scalar
elements whose calls run no code of a struct. -/
theorem listInit_parts {prog : Program} {t : Ty} {init : Option Expr} (h : listInit prog t init = true) :
    ∃ u es, t = .list u ∧ init = some (.list (.list u) es) ∧ (u = .int ∨ u = .bool) ∧
      (∀ e ∈ es, scalarExpr e = true) ∧ ∀ e ∈ es, callsFree prog e = true := by
  match t, init, h with
  | .list u, some (.list (.list u') es), h =>
    simp only [listInit, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at h
    obtain ⟨⟨elem, eq⟩, scalar⟩ := h
    subst eq
    exact ⟨_, es, rfl, rfl, elem, fun e mem => (scalar e mem).1, fun e mem => (scalar e mem).2⟩

/-- The elements of a literal that avoids the list variables avoid them. -/
theorem avoids_list {prog : Program} {L : List Name} {t : Ty} {es : List Expr} (h : avoids prog L (.list t es) = true) :
    ∀ e ∈ es, avoids prog L e = true := by
  rw [avoids, avoidsList_eq_all, List.all_eq_true] at h
  exact h

end MojoGrimoire.Soundness
