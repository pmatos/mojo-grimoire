import MojoGrimoire.Core.Program
import MojoGrimoire.Core.Optional
import MojoGrimoire.Core.TypeValue

/-!
The source and elaborated domains of the core calculus (#459).
Source includes the core forms produced by inference and desugaring.
Elaboration alone introduces explicit destruction, temporary cells, and
names beginning with `%`. A source program may still have type, ownership
or declaration errors. Its declaration-order metadata imposes no
restriction on source membership.
-/

namespace MojoGrimoire.Core

mutual
/-- A type in source cannot name an elaboration temporary. Desugared type
names, including names marked hidden by the parser, remain available. -/
def Ty.sourceNames : Ty → Bool
  | .struct n => !isTempName n
  | .list t | .listIter t _ | .array t _ => t.sourceNames
  | .fn ps r _ => ps.sourceNames && r.sourceNames
  | .num _ | .bool | .str _ | .string | .noneType | .unknown => true

/-- The types of a function type's parameters cannot name an elaboration
temporary either. -/
def FnParams.sourceNames : FnParams → Bool
  | .nil => true
  | .cons _ _ t ps => t.sourceNames && ps.sourceNames
end

mutual
/-- Source locations, including computed indices and borrowed transfers. -/
def Place.sourceSyntax : Place → Bool
  | .var x => !isTempName x
  | .deref x e => x.startsWith "$ref" && e.sourceSyntax
  | .field p f => p.sourceSyntax && !isTempName f
  | .index p e => p.sourceSyntax && e.sourceSyntax
  | .transferred p => p.sourceSyntax

/-- Source expressions can use every ordinary operand. They cannot fill a
temporary cell or perform the explicit destructions of an elaboration. -/
def Expr.sourceSyntax : Expr → Bool
  | .int _ | .num _ | .bool _ | .str _ => true
  | .place p | .transfer p | .copy p => p.sourceSyntax
  | .call f args => !isTempName f && sourceOperands args
  | .method p m args => p.sourceSyntax && !isTempName m && sourceOperands args
  | .unary _ a => a.sourceSyntax
  | .binary _ a b => a.sourceSyntax && b.sourceSyntax
  | .list t es | .listInit t es => t.sourceNames && sourceOperands es
  | .funRef f => !isTempName f
  | .callValue t c args => t.sourceNames && c.sourceSyntax && sourceOperands args
  | .temp .. | .withDrops .. => false

/-- Every operand in the list belongs to source syntax. -/
def sourceOperands : List Expr → Bool
  | [] => true
  | e :: es => e.sourceSyntax && sourceOperands es
end

mutual
/-- A source statement has ordinary local names, source operands and source
statements throughout its nested branches and loops. -/
def Stmt.sourceSyntax : Stmt → Bool
  | .pass => true
  | .decl x t e => !isTempName x && t.sourceNames && e.all Expr.sourceSyntax
  | .refDecl x e => !isTempName x && e.sourceSyntax
  | .assign p e => p.sourceSyntax && e.sourceSyntax
  | .expr e | .discard e => e.sourceSyntax
  | .print es => sourceOperands es
  | .ifElse c a b => c.sourceSyntax && sourceBlock a && sourceBlock b
  | .whileLoop c b => c.sourceSyntax && sourceBlock b
  | .ret e => e.all Expr.sourceSyntax
  | .loopExit _ => true
  | .drop _ | .dropIfPresent _ => false

/-- All statements of a source block belong to source syntax. -/
def sourceBlock : List Stmt → Bool
  | [] => true
  | s :: b => s.sourceSyntax && sourceBlock b
end

/-- The assertion that a statement belongs to source syntax. -/
abbrev Stmt.IsSource (s : Stmt) : Prop := s.sourceSyntax = true

/-- An ordinary declaration in source cannot bind an elaboration cell. -/
theorem Stmt.IsSource.decl_name {x : Name} {t : Ty} {e : Option Expr}
    (h : (Stmt.decl x t e).IsSource) : isTempName x = false := by
  simp [Stmt.IsSource, Stmt.sourceSyntax] at h
  exact h.1.1

/-- A statement in a source block is a source statement. -/
theorem sourceBlock_iff (b : List Stmt) :
    sourceBlock b = true ↔ ∀ s ∈ b, s.IsSource := by
  induction b with
  | nil => simp [sourceBlock]
  | cons s b ih => simp [sourceBlock, Stmt.IsSource, ih]

/-- A source function has ordinary parameter and origin names and a source
body. Resolved method names may contain the qualification used by the parser. -/
def FunDecl.sourceSyntax (fd : FunDecl) : Bool :=
  !isTempName fd.name && fd.result.sourceNames &&
  fd.params.all (fun p => !isTempName p.name && p.ty.sourceNames) &&
  fd.originNames.all (!isTempName ·) && sourceBlock fd.body

/-- All the recorded parts of a source struct are source, including
earlier initializer declarations retained for diagnosis. A struct is bound
by an identifier token, distinct from internal names for hidden type uses,
or has a name in backticks, or is a type of the prelude applied to its arguments, such as one of tuples,
that the program uses (`isAppliedName`), or a library type that it cannot name
(`hiddenFileTypes`), or the type of a type's name that it uses as a value
(`typeValueName`). -/
def StructDecl.sourceSyntax (sd : StructDecl) : Bool :=
  (Name.isStructName sd.name || sd.name.startsWith "`" || isAppliedName sd.name || hiddenFileTypes.contains sd.name || (typeValue? sd.name).isSome) &&
  sd.fields.all (fun (n, t) => !isTempName n && t.sourceNames) &&
  sd.init.all FunDecl.sourceSyntax && sd.deinit.all sourceBlock &&
  sd.methods.all FunDecl.sourceSyntax && sd.replacedInits.all FunDecl.sourceSyntax

/-- Source cannot bind a struct under the internal name used when a value
hides a type. The type occurrence itself is still part of the source grammar. -/
theorem StructDecl.sourceSyntax_not_hidden (sd : StructDecl) (source : sd.sourceSyntax = true) (x : Name) :
    sd.name ≠ "$" ++ x := by
  intro hidden
  have start : isAppliedName ("$" ++ x) = false := by
    have slice : ("$" ++ x == sliceTyName) = false := by
      refine beq_false_of_ne fun h => ?_
      simpa [sliceTyName] using congrArg String.toList h
    have static : ("$" ++ x == staticName) = false := by
      refine beq_false_of_ne fun h => ?_
      simpa [staticName] using congrArg String.toList h
    have codepoint : ("$" ++ x == codepointName) = false := by
      refine beq_false_of_ne fun h => ?_
      simpa [codepointName] using congrArg String.toList h
    have none : ("$" ++ x == noneTypeName) = false := by
      refine beq_false_of_ne fun h => ?_
      simpa [noneTypeName] using congrArg String.toList h
    simp [isAppliedName, isTupleName, isOptionalName, isLibraryName, isVectorName, String.startsWith_string_iff, slice, static, codepoint, none]
  have file : "$" ++ x ∉ hiddenFileTypes := by
    simp only [hiddenFileTypes, appliedName, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, not_or]
    repeat' constructor
    all_goals intro h; simpa using congrArg String.toList h
  have named : (typeValue? ("$" ++ x)).isSome = false := by
    simp [typeValue?, String.startsWith_string_iff]
  simp [StructDecl.sourceSyntax,hidden,Name.isStructName,Name.isIdentifier,Name.isStart,String.startsWith_string_iff,start,file,named] at source

/-- The syntactic domain of inputs to a single elaboration. It includes
ill-typed programs and does not consult the checker or interpreter. -/
abbrev Program.IsSource (p : Program) : Prop :=
  p.funs.all FunDecl.sourceSyntax && p.structs.all StructDecl.sourceSyntax

/-- Searching a source program for a struct under any hidden-type marker
always fails, including in hand-built programs with invalid declarations. -/
theorem Program.IsSource.findHidden {p : Program} (source : p.IsSource) (x : Name) :
    p.structs.find? (fun sd => sd.name == "$" ++ x) = none := by
  simp only [Program.IsSource, Bool.and_eq_true] at source
  have structs := source.2
  apply List.find?_eq_none.mpr
  intro sd mem
  simpa using StructDecl.sourceSyntax_not_hidden sd (List.all_eq_true.mp structs sd mem) x

/-- A core program in source form. The evidence is erased at execution. -/
structure SourceProgram where
  core : Program
  source : core.IsSource

/-- Recognizes source syntax in a core program without changing it. -/
def SourceProgram.ofCore? (p : Program) : Option SourceProgram :=
  if h : p.IsSource then some ⟨p, h⟩ else none

/-- Recognition succeeds exactly for the source grammar. -/
theorem SourceProgram.ofCore?_isSome (p : Program) :
    (ofCore? p).isSome = true ↔ p.IsSource := by
  unfold ofCore?
  split <;> rename_i h
  · exact ⟨fun _ => h, fun _ => rfl⟩
  · exact ⟨fun hsome => by contradiction, fun hs => (h hs).elim⟩

/-- An elaborated core program. Its explicit ownership operations are
available to the checker and interpreter. -/
structure ElaboratedProgram where
  core : Program

end MojoGrimoire.Core
