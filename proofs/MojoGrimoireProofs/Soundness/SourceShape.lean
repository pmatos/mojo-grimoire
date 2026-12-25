import MojoGrimoireProofs.Check.CalleeNames
import MojoGrimoireProofs.Soundness.InitializerGrammar

/-!
What the soundness proof asks of a program beside the grammar of a fragment.
The model gives names and forms of its own to operations that the text of a
program cannot write as a call, as `$try` for the head of a `try` statement.
A program with such a name can pass the checker and get stuck in the model,
so the proof leaves it out (`SourceShape`).
-/

namespace MojoGrimoire.Soundness

open MojoGrimoire.Core MojoGrimoire.Check

/-- Whether a call may name `f`: a plain name that the standard library does not
take first, which is a function of the program, one of its structs, or the
standard library's `len` or `print`. A struct that is built is neither passed in
registers nor one that can be printed, and has no members but its own, and its
name is not `len`. -/
def sourceCallee (prog : Program) (f : Name) : Bool :=
  plainName f && !takenNames.contains f && match findStruct prog f with
    | some sd => f != "len" && !sd.registerPassable && !printable prog (.struct f) && !ownMembers f
    | none => f == "len" || f == "print" || (findCallee prog f).isSome

mutual
/-- Whether each call in the expression `e` has a callee that a program can
write (`sourceCallee`), and no operand is converted to a named number type. -/
def sourceExpr (prog : Program) : Expr → Bool
  | .call f args => sourceCallee prog f && sourceExprs prog args
  | .unary op a => noCast op && sourceExpr prog a
  | .binary _ a b => sourceExpr prog a && sourceExpr prog b
  | .place (.index _ i) => sourceExpr prog i
  | .method _ _ args => sourceExprs prog args
  | .list _ es => sourceExprs prog es
  | _ => true

/-- Whether `sourceExpr` holds of each expression. -/
def sourceExprs (prog : Program) : List Expr → Bool
  | [] => true
  | e :: rest => sourceExpr prog e && sourceExprs prog rest
end

mutual
/-- Whether `sourceExpr` holds of each expression in the statement `s`. -/
def sourceStmt (prog : Program) : Stmt → Bool
  | .expr e | .ret (some e) => sourceExpr prog e
  | .assign p e => sourceExpr prog (.place p) && sourceExpr prog e
  | .decl _ _ init => init.all (sourceExpr prog)
  | .print args => sourceExprs prog args
  | .ifElse c yes no => sourceExpr prog c && sourceBlock prog yes && sourceBlock prog no
  | .whileLoop c body => sourceExpr prog c && sourceBlock prog body
  | _ => true

/-- Whether `sourceStmt` holds of each statement of a block. -/
def sourceBlock (prog : Program) : List Stmt → Bool
  | [] => true
  | s :: rest => sourceStmt prog s && sourceBlock prog rest
end

/-- Whether `t` is no type of a struct that names origins. -/
def ownType : Ty → Bool
  | .struct s => !s.endsWith "}"
  | _ => true

/-- The conditions on a program beside the grammar of its fragment: its structs
are plain ones, whose names and fields are no form of a type of the standard
library, its calls name what a program can write, no parameter of an
initializer has the name of a struct, no function names the type of its
errors, and no parameter has an origin of its own or a type that names one. -/
structure SourceShape (prog : Program) : Prop where
  plain : PlainStructs prog
  members : ∀ sd ∈ prog.structs, ownMembers sd.name = false
  fields : ∀ sd ∈ prog.structs, ∀ d ∈ sd.fields, isElementField d.1 = false
  funs : ∀ fd ∈ prog.funs, sourceBlock prog fd.body = true
  inits : ∀ sd ∈ prog.structs, ∀ fd, sd.init = some fd →
    sourceBlock prog fd.body = true ∧ ∀ p ∈ fd.params, findStruct prog p.name = none
  errors : PlainErrors prog
  origins : PlainOrigins prog
  types : ∀ fd ∈ prog.funs, ∀ p ∈ fd.params, ownType p.ty = true
  initTypes : ∀ sd ∈ prog.structs, ∀ fd, sd.init = some fd → ∀ p ∈ fd.params, ownType p.ty = true

theorem sourceExprs_eq_all (prog : Program) (es : List Expr) : sourceExprs prog es = es.all (sourceExpr prog) := by
  induction es with
  | nil => rfl
  | cons e rest ih => simp [sourceExprs, ih]

/-- A callee that a program can write is an ordinary one. -/
theorem sourceCallee_ordinary {prog : Program} {f : Name} (h : sourceCallee prog f = true) : OrdinaryCallee f := by
  simp only [sourceCallee, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact ordinary_of_plainName h.1.1 (by simpa using h.1.2)

/-- An ordinary callee that is no struct is a function of the program. -/
theorem ordinaryCallee_mem {prog : Program} {f : Name} {fd : FunDecl} (ordinary : OrdinaryCallee f)
    (found : findCallee prog f = some fd) : fd ∈ prog.funs := by
  unfold findCallee at found
  rw [ordinary.noMethod] at found
  split at found
  · next g function =>
    cases found
    simp only [findFun, ordinary.turns, Bool.not_false, ite_true, Option.orElse_eq_orElse, Option.orElse_eq_or,
      Option.or_none] at function
    exact List.mem_of_find?_eq_some function
  · contradiction
  · cases found

/-- A callee that a program can write and that runs no code of a struct is one
that the proof's grammar admits. -/
theorem opFree_of_source {prog : Program} {f : Name} (free : structFree prog f = true)
    (h : sourceCallee prog f = true) : opFree prog f = true := by
  have ordinary := sourceCallee_ordinary h
  have fits : ((unfitSig f).isNone || (findCallee prog f).isSome) = true := by
    simp only [sourceCallee, Bool.and_eq_true] at h
    have found := h.2
    split at found
    · next sd is =>
      rw [structFree, ordinary.struct prog, is] at free
      simp at free
    · simp only [Bool.or_eq_true, beq_iff_eq] at found
      rcases found with (rfl | rfl) | found
      · rw [show unfitSig "len" = none by decide +kernel]; rfl
      · rw [show unfitSig "print" = none by decide +kernel]; rfl
      · rw [found, Bool.or_true]
  simp [opFree, free, ordinary.named, fits]

/-- Among the callees that a program can write, the proof's grammar leaves out
only those that run code of a struct. -/
theorem opFree_eq {prog : Program} {f : Name} (h : sourceCallee prog f = true) :
    structFree prog f = opFree prog f := by
  cases free : structFree prog f with
  | true => exact (opFree_of_source free h).symm
  | false => simp [opFree, free]

end MojoGrimoire.Soundness
