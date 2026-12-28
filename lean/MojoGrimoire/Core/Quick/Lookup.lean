import MojoGrimoire.Core.Equality
import MojoGrimoire.Core.ProgramFacts

/-!
Finding a function or a struct by its name, as a run does it. A program's
declarations are lists, and to go through one takes time that grows with the
program. `Program.indexed` gives a long program tables of its names (`Index`),
which change no meaning: a program with them is equal to the program without.
The theorems let compiled code use the tables in place of a search
(`funNamed`, `structNamed`).

The tables hold for the lists that they were made from. A lookup compares
these with the program's lists, which takes no time when they are the same
object in memory. A program made from an indexed one has other lists, which
are compared at length, so it is given tables of its own, or none.
-/

namespace MojoGrimoire.Core

theorem Expr.beqOption_iff (a b : Option Expr) : Expr.beqOption a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [Expr.beqOption, Expr.beq_iff]

private theorem placeBeq_eq (p q : Place) : (p == q) = Place.beq p q := rfl

mutual
/-- The comparison of statements is equality. -/
theorem Stmt.beq_iff (s t : Stmt) : s.beq t = true ↔ s = t := by
  match s with
  | .pass | .decl .. | .refDecl .. | .assign .. | .expr _ | .discard _ | .print _ | .ifElse .. |
    .whileLoop .. | .ret _ | .drop _ | .dropIfPresent _ | .loopExit _ =>
    cases t <;> simp [Stmt.beq, placeBeq_eq, Place.beq_iff, Expr.beq_iff, Expr.beqList_iff,
      Expr.beqOption_iff, Stmt.beqList_iff, and_assoc]
termination_by structural s

/-- The comparison of blocks is equality. -/
theorem Stmt.beqList_iff (ss ts : List Stmt) : Stmt.beqList ss ts = true ↔ ss = ts := by
  match ss with
  | [] | _ :: _ => cases ts <;> simp [Stmt.beqList, Stmt.beq_iff, Stmt.beqList_iff]
termination_by structural ss
end

local instance : DecidableEq Stmt := fun a b => decidable_of_iff _ (Stmt.beq_iff a b)
deriving instance DecidableEq for Param
deriving instance DecidableEq for Raising
deriving instance DecidableEq for FunDecl
deriving instance DecidableEq for StructDecl

/-- Whether two functions are equal, known at once when they are one object. -/
def sameFun (a b : FunDecl) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ => inferInstance

/-- Whether two lists of functions are equal, known at once when they are one
object. -/
def sameFuns (a b : List FunDecl) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ => inferInstance

/-- Whether two lists of structs are equal, known at once when they are one
object. -/
def sameStructs (a b : List StructDecl) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ => inferInstance

/-- The first element of `xs` of each name. -/
def firstNamed {α : Type} (name : α → Name) : List α → Std.HashMap Name α
  | [] => ∅
  | x :: xs => (firstNamed name xs).insert (name x) x

theorem firstNamed_eq {α : Type} (name : α → Name) (xs : List α) (f : Name) :
    (firstNamed name xs)[f]? = xs.find? (name · == f) := by
  induction xs with
  | nil => simp [firstNamed]
  | cons x xs ih =>
    rw [firstNamed, Std.HashMap.getElem?_insert, ih, List.find?_cons]
    cases name x == f <;> simp

/-- The names of the functions `fds`, and those that several of them have. -/
def repeatedNames : List FunDecl → Std.HashSet Name × Std.HashSet Name
  | [] => (∅, ∅)
  | fd :: fds =>
    let (seen, twice) := repeatedNames fds
    (seen.insert fd.name, if seen.contains fd.name then twice.insert fd.name else twice)

theorem repeatedNames_eq (fds : List FunDecl) (f : Name) :
    (repeatedNames fds).1.contains f = decide (0 < (fds.filter (·.name == f)).length) ∧
      (repeatedNames fds).2.contains f = decide (1 < (fds.filter (·.name == f)).length) := by
  induction fds with
  | nil => simp [repeatedNames]
  | cons fd fds ih =>
    obtain ⟨seen, twice⟩ := ih
    by_cases h : fd.name = f
    · subst h
      constructor
      · simp [repeatedNames]
      · have more : ((fd :: fds).filter (·.name == fd.name)).length =
            (fds.filter (·.name == fd.name)).length + 1 := by simp
        rw [more]
        simp only [repeatedNames]
        split <;> rename_i h <;> rw [seen, decide_eq_true_eq] at h
        · simp [h]
        · rw [twice]
          simp only [decide_eq_decide]
          omega
    · constructor
      · simp [repeatedNames, seen, h]
      · simp only [repeatedNames]
        split <;> simp [twice, h]

/-- What each of the names `fs` stands for as a callee: a method or not. -/
def methodParts : List Name → Std.HashMap Name (Option (Name × Name × Bool))
  | [] => ∅
  | f :: fs => (methodParts fs).insert f (calleeMethod f)

theorem methodParts_eq (fs : List Name) (f : Name) :
    ∀ m ∈ (methodParts fs)[f]?, calleeMethod f = m := by
  induction fs with
  | nil => simp [methodParts]
  | cons g fs ih =>
    rw [methodParts, Std.HashMap.getElem?_insert]
    split
    · rename_i e
      rw [← eq_of_beq e]
      simp
    · exact ih

/-- The tables of the structs `structs` and the functions `funs`. -/
def Index.of (structs : List StructDecl) (funs : List FunDecl) : Index where
  structs := structs
  funs := funs
  structAt := .mk fun _ => firstNamed (·.name) structs
  funAt := .mk fun _ => firstNamed (·.name) funs
  repeated := .mk fun _ => (repeatedNames funs).2
  methodAt := .mk fun _ => methodParts <| funs.map (·.name) ++ structs.flatMap fun sd => sd.name ::
    sd.methods.flatMap fun fd => [methodCallee sd.name fd.name, methodCallee sd.name fd.name true]
  copyInits := structs.any (·.copyInit.isSome)
  moveInits := structs.any (·.moveInit.isSome)
  late := .mk fun _ => structs.any (·.readsLate)
  structAt_eq := firstNamed_eq _ _
  funAt_eq := firstNamed_eq _ _
  repeated_eq f := (repeatedNames_eq _ f).2
  methodAt_eq := methodParts_eq _
  copyInits_eq := rfl
  moveInits_eq := rfl
  late_eq := rfl

/-- The program with tables of its names. -/
def Program.withTables (prog : Program) : Program :=
  { prog with index := Squash.mk (some (Index.of prog.structs prog.funs)) }

/-- Whether the program has so many declarations that work to save time later
takes less than it saves. -/
def Program.isLong (prog : Program) : Bool :=
  !(prog.funs.drop 32).isEmpty || !(prog.structs.drop 32).isEmpty

/-- The program, with tables of its names if it is long. In a short one a
search takes less time than the tables take to make. -/
def Program.indexed (prog : Program) : Program :=
  if prog.isLong then prog.withTables else { prog with index := Squash.mk none }

/-- The tables change no meaning. -/
@[simp] theorem Program.withTables_eq (prog : Program) : prog.withTables = prog := by
  unfold Program.withTables
  congr 1
  exact Subsingleton.elim _ _

/-- The tables change no meaning. -/
@[simp] theorem Program.indexed_eq (prog : Program) : prog.indexed = prog := by
  unfold Program.indexed
  split
  · exact prog.withTables_eq
  · congr 1
    exact Subsingleton.elim _ _

/-- What `use` makes of the tables when they are those of the structs of
`prog`, and otherwise `search`, which is the same. -/
@[inline] def Index.forStructs {α : Type} (prog : Program) (search : Unit → α) (use : Index → α) :
    Option Index → α
  | none => search ()
  | some ix => match sameStructs ix.structs prog.structs with
    | isTrue _ => use ix
    | isFalse _ => search ()

@[inherit_doc Index.forStructs, inline] def Index.forFuns {α : Type} (prog : Program)
    (search : Unit → α) (use : Index → α) : Option Index → α
  | none => search ()
  | some ix => match sameFuns ix.funs prog.funs with
    | isTrue _ => use ix
    | isFalse _ => search ()

theorem Index.forStructs_eq {α : Type} {prog : Program} {search : Unit → α} {use : Index → α}
    (h : ∀ ix, ix.structs = prog.structs → use ix = search ()) (ix : Option Index) :
    Index.forStructs prog search use ix = search () := by
  unfold Index.forStructs
  split
  · rfl
  · split
    · exact h _ ‹_›
    · rfl

theorem Index.forFuns_eq {α : Type} {prog : Program} {search : Unit → α} {use : Index → α}
    (h : ∀ ix, ix.funs = prog.funs → use ix = search ()) (ix : Option Index) :
    Index.forFuns prog search use ix = search () := by
  unfold Index.forFuns
  split
  · rfl
  · split
    · exact h _ ‹_›
    · rfl

/-- What `f` gives for the tables of a program, which is `a` for every table. -/
@[inline] def withIndex {α : Type} (ix : Squash (Option Index)) (f : Option Index → α) {a : α}
    (h : ∀ ix, f ix = a) : α :=
  Quot.lift f (fun _ _ _ => (h _).trans (h _).symm) ix

theorem withIndex_eq {α : Type} (ix : Squash (Option Index)) (f : Option Index → α) {a : α}
    (h : ∀ ix, f ix = a) : withIndex ix f h = a := by
  rcases ix with ⟨ix⟩
  exact h ix

/-- The first struct named `s`. -/
def structNamed (prog : Program) (s : Name) : Option StructDecl :=
  withIndex prog.index (Index.forStructs prog (fun _ => prog.structs.find? (·.name == s)) (·.structAt.get[s]?))
    (Index.forStructs_eq fun ix e => by rw [ix.structAt_eq, e])

theorem structNamed_eq (prog : Program) (s : Name) :
    structNamed prog s = prog.structs.find? (·.name == s) := withIndex_eq _ _ _

/-- The first function named `f`. -/
def funNamed (prog : Program) (f : Name) : Option FunDecl :=
  withIndex prog.index (Index.forFuns prog (fun _ => prog.funs.find? (·.name == f)) (·.funAt.get[f]?))
    (Index.forFuns_eq fun ix e => by rw [ix.funAt_eq, e])

theorem funNamed_eq (prog : Program) (f : Name) :
    funNamed prog f = prog.funs.find? (·.name == f) := withIndex_eq _ _ _

/-- `repeats`, from the tables of the program when it has some. -/
def quickRepeats (prog : Program) (f : Name) : Bool :=
  withIndex prog.index (Index.forFuns prog (fun _ => repeats prog f) (·.repeated.get.contains f))
    (Index.forFuns_eq fun ix e => by rw [ix.repeated_eq, e, repeats])

@[csimp] theorem repeats_eq_quick : repeats = quickRepeats := by
  funext prog f
  exact (withIndex_eq _ _ _).symm

/-- What the callee `f` stands for as a method (`calleeMethod`). -/
def methodNamed (prog : Program) (f : Name) : Option (Name × Name × Bool) :=
  withIndex prog.index (fun
    | none => calleeMethod f
    | some ix => match ix.methodAt.get[f]? with
      | some m => m
      | none => calleeMethod f) fun
    | none => rfl
    | some ix => by
      dsimp only
      split
      · exact (ix.methodAt_eq f _ ‹_›).symm
      · rfl

theorem methodNamed_eq (prog : Program) (f : Name) : methodNamed prog f = calleeMethod f :=
  withIndex_eq _ _ _

/-- Whether a struct declares a copy initializer. -/
def hasCopyInit (prog : Program) : Bool :=
  withIndex prog.index (Index.forStructs prog (fun _ => prog.structs.any (·.copyInit.isSome)) (·.copyInits))
    (Index.forStructs_eq fun ix e => by rw [ix.copyInits_eq, e])

theorem hasCopyInit_eq (prog : Program) :
    hasCopyInit prog = prog.structs.any (·.copyInit.isSome) := withIndex_eq _ _ _

/-- Whether a struct declares a move initializer. -/
def hasMoveInit (prog : Program) : Bool :=
  withIndex prog.index (Index.forStructs prog (fun _ => prog.structs.any (·.moveInit.isSome)) (·.moveInits))
    (Index.forStructs_eq fun ix e => by rw [ix.moveInits_eq, e])

theorem hasMoveInit_eq (prog : Program) :
    hasMoveInit prog = prog.structs.any (·.moveInit.isSome) := withIndex_eq _ _ _

/-- `readsLate`, from the tables of the program when it has some. -/
def quickReadsLate (prog : Program) : Bool :=
  withIndex prog.index (Index.forStructs prog (fun _ => prog.structs.any (·.readsLate)) (·.late.get))
    (Index.forStructs_eq fun ix e => by rw [ix.late_eq, e])

@[csimp] theorem readsLate_eq_quick : readsLate = quickReadsLate := by
  funext prog
  exact (withIndex_eq _ _ _).symm

/-- `declaresInit`, from the tables of the program when it has some. -/
def quickDeclaresInit (prog : Program) (copy : Bool) : Bool :=
  if copy then hasCopyInit prog else hasMoveInit prog

@[csimp] theorem declaresInit_eq_quick : declaresInit = quickDeclaresInit := by
  funext prog copy
  cases copy <;> simp [declaresInit, quickDeclaresInit, hasCopyInit_eq, hasMoveInit_eq]

end MojoGrimoire.Core
