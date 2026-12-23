import MojoGrimoireProofs.Soundness.ListFragment

/-!
The second version of the fragment of functions with list locals: reading
and changing the elements of a list local. A function of the fragment may,
beside what the first version, `ListFunctions.v1`, admits:
- read an element `xs[i]` of one of its list variables, with any index of
  the fragment, wherever a scalar expression goes;
- use a scalar expression as a statement, and assign an element, `xs[i] = e`;
- add an element with an `xs.append(e)` statement;
- take one out with `xs.pop()` or `xs.pop(i)`, as a statement or as the
  whole initializer or assigned value of a scalar variable;
- assign a whole list a literal, and declare a list variable without a
  value.

An element is never passed to a `mut` parameter. The positions above
are the only places this fragment admits `pop`. A list variable is
otherwise named only as the argument of the standard library's `len`,
as in the first version.

`ListFunctions`, the fragment that `soundListFunctions` is about, is this
version, and every program of the first version is one of it
(`ListFunctions.v1.included`).
-/

namespace MojoGrimoire.Soundness

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab

namespace ListFunctions.v2

/-- Whether no argument among `args` of a call of `f` is an element of a
list that a function of the program `prog` named `f` takes `mut`. -/
def noElemMut (prog : Program) (f : Name) (args : List Expr) : Bool :=
  (findCallee prog f).all fun fd => (fd.params.zip args).all fun (prm, a) =>
    prm.conv != .mutable || !(a matches .place (.index ..))

mutual
/-- The scalar expressions of the fragment, in a function of the program
`prog` whose list variables are `L`: literals, variables that are no list
variable, an element of a list variable at an index of the fragment, a
call that runs no code of a struct, of the standard library's `len` of a
variable, or with arguments of the fragment, none of them an element
passed `mut`, and operators on expressions of the fragment. -/
def expr (prog : Program) (L : List Name) : Expr → Bool
  | .int _ | .bool _ => true
  | .place (.var x) => !L.contains x
  | .place (.index (.var x) i) => L.contains x && expr prog L i
  | .call f args => structFree prog f &&
      ((f == "len" && (findCallee prog "len").isNone && args matches [.place (.var _)]) ||
        noElemMut prog f args && exprs prog L args)
  | .unary _ a => expr prog L a
  | .binary _ a b => expr prog L a && expr prog L b
  | _ => false

/-- Whether each of the expressions `es` is an expression of the fragment. -/
def exprs (prog : Program) (L : List Name) : List Expr → Bool
  | [] => true
  | e :: es => expr prog L e && exprs prog L es
end

/-- A literal of the type `List[u]`, with `u` an `Int` or a `Bool`, whose
elements are expressions of the fragment. -/
def literal (prog : Program) (L : List Name) : Expr → Bool
  | .list (.list u) es => (u == .int || u == .bool) && exprs prog L es
  | _ => false

/-- A call of `pop` on a list variable, with no index or an index of the
fragment. -/
def pop (prog : Program) (L : List Name) : Expr → Bool
  | .method (.var x) "pop" [] => L.contains x
  | .method (.var x) "pop" [i] => L.contains x && expr prog L i
  | _ => false

/-- A call of `append` on a list variable with an element of the fragment,
or of `pop`, as a statement. -/
def change (prog : Program) (L : List Name) : Expr → Bool
  | .method (.var x) "append" [e] => L.contains x && expr prog L e
  | e => pop prog L e

/-- The declaration of a list variable of the type `t`: `List[u]`, with
`u` an `Int` or a `Bool`, with no value, or with a literal of that type
whose elements are expressions of the fragment. -/
def listDecl (prog : Program) (L : List Name) : Ty → Option Expr → Bool
  | .list u, none => u == .int || u == .bool
  | .list u, some (.list (.list u') es) => (u == .int || u == .bool) && u' == u && exprs prog L es
  | _, _ => false

mutual
/-- The statements of the fragment, in a function of the program `prog`
whose list variables are `L`. -/
def stmt (prog : Program) (L : List Name) : Stmt → Bool
  | .pass => true
  | .expr e => expr prog L e || change prog L e
  | .ret none => true
  | .ret (some e) => expr prog L e
  | .decl x t init =>
    if L.contains x then listDecl prog L t init
    else (t == .int || t == .bool) && init.all fun e => expr prog L e || pop prog L e
  | .assign (.var x) e =>
    if L.contains x then expr prog L e || literal prog L e else expr prog L e || pop prog L e
  | .assign (.index (.var x) i) e => L.contains x && expr prog L i && expr prog L e
  | .print args => exprs prog L args
  | .ifElse c yes no => expr prog L c && block prog L yes && block prog L no
  | .whileLoop c body => expr prog L c && block prog L body
  | _ => false

/-- A block of statements of the fragment. -/
def block (prog : Program) (L : List Name) : List Stmt → Bool
  | [] => true
  | s :: rest => stmt prog L s && block prog L rest
end

/-- A function of the fragment: it takes scalar parameters, none named
like one of its list variables, returns `None`, an `Int` or a `Bool`, has
no origin, and its body is in the fragment's grammar. -/
def function (prog : Program) (fd : FunDecl) : Bool :=
  fd.params.all (fun prm => scalarParam prm && !(listNamesBlock fd.body).contains prm.name) &&
    (fd.result == .noneType || fd.result == .int || fd.result == .bool) && fd.origin.isNone &&
    block prog (listNamesBlock fd.body) fd.body

end ListFunctions.v2

/-- The programs whose functions read and change the elements of their
list locals: functions of the fragment, in any number, beside structs that
declare no destructor and that elaboration leaves as they are. No call in
a function body runs code of a struct. -/
def ListFunctions.v2 (prog : Program) : Prop :=
  (∀ sd ∈ prog.structs, declaresDestructor sd = false ∧ elabStruct prog sd = sd) ∧
    ∀ fd ∈ prog.funs, ListFunctions.v2.function prog fd = true ∧ blockFree prog fd.body = true

/-- The fragment of functions with list locals, which reads and changes
their elements: the second version, `ListFunctions.v2`. -/
def ListFunctions : Program → Prop := ListFunctions.v2

namespace ListFunctions.v2

theorem exprs_eq_all (prog : Program) (L : List Name) (es : List Expr) :
    exprs prog L es = es.all (expr prog L) := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [exprs, ih]

/-- No argument of a scalar call is an element. -/
theorem noElemMut_scalar {prog : Program} {f : Name} {args : List Expr} (h : scalarArgs args = true) :
    noElemMut prog f args = true := by
  unfold noElemMut
  rw [Option.all_eq_true]
  intro fd _
  rw [List.all_eq_true]
  rintro ⟨prm, a⟩ mem
  rw [scalarArgs_eq_all, List.all_eq_true] at h
  have ha := h a (List.of_mem_zip mem).2
  clear mem
  cases a with
  | place p => cases p <;> first | (simp [scalarExpr] at ha; done) | simp
  | _ => simp


/-- Every program that `ListFunctions` covers, the second version covers:
`ListFunctions` is the second version. -/
theorem contains : ∀ prog, ListFunctions prog → ListFunctions.v2 prog :=
  fun _ h => h

end ListFunctions.v2

end MojoGrimoire.Soundness
