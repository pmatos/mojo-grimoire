import MojoGrimoire.Interp.Loop
import MojoGrimoire.Interp.MadeCopies
import MojoGrimoire.Check.Cycles

/-!
How parameters are passed, and which callees are no internal name of an
operation of the model (`OrdinaryCallee`): their signatures are those of the
program's functions and structs.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

theorem passedByValue_owned (prog : Program) {prm : Param} (h : prm.conv = .owned) :
    passedByValue prog prm = true := by
  simp [passedByValue, h]

theorem passedByValue_mutable (prog : Program) {prm : Param} (h : prm.conv = .mutable) :
    passedByValue prog prm = false := by
  simp [passedByValue, h]

theorem passedByValue_read (prog : Program) {prm : Param} (h : prm.conv = .read) :
    passedByValue prog prm = byValueIn prog prm.ty := by
  simp [passedByValue, h]

/-- An `Int`, a `Bool` and `None` are passed by value. -/
theorem byValueIn_scalar (prog : Program) {t : Ty} (h : t = .int ∨ t = .bool ∨ t = .noneType) :
    byValueIn prog t = true := by
  rcases h with rfl | rfl | rfl <;> rfl

/-- A struct of the program has its own declaration as its data. Only a name
that the program does not declare is looked up among the types of `range`. -/
theorem dataStruct_found {prog : Program} {s : Name} {sd : StructDecl} (found : findStruct prog s = some sd) :
    dataStruct prog s = some sd := by
  simp [dataStruct, found]

/-- A struct is passed by value exactly when it is register passable. -/
theorem byValueIn_struct (prog : Program) (s : Name) :
    byValueIn prog (.struct s) = (dataStruct prog s).any (·.registerPassable) := by
  simp [byValueIn, Ty.byValue]

/-- Whether `f` names a function of the standard library, other than `len` and
`print`, that a call finds when the program declares none of that name, or
the internal name of such a call. -/
def standardCall (f : Name) : Bool :=
  ["String", "range", "iter", "next", "Error", "$caught", "$raise", "$String$write", "$success",
    "$leaving", "$broken", "$typeMissing", "$var", "$ref", "$elements",
    "$catch", "$throw", "$unhandled", "$noCommon", "$misraised", rangeMore, rangeNext,
    stringWriteAll, stringWritePart, stringWriteRepr, stringWriteOpen, stringWriteClose, exponentCall].contains f

/-- A callee that is no internal name of an operation of the model: not an
operation on strings, numbers, hashes, tables or vectors, not a tuple, a
set, a `None`, an `in` or an `is` call, not what gathers the arguments of a `*xs`, not what `T(copy=x)` stands for, not a chain of comparisons with no common type, not an operation of a pattern, not the use of a trait that a type lacks, not a call with a misbound keyword, not one whose arguments
have turns, not the name of a type that names origins, not a choice between two places, not the head of a guarded block (`try`, `finally`, `match`), not what makes a constant, and not what writes the `repr` of a list. Nor is it a
function of the standard library but `len` and `print` (`standardCall`). -/
structure OrdinaryCallee (f : Name) : Prop where
  string : stringOp f = none
  inPlace : numInPlaceSig f = none
  library : (hashSig f <|> tableSig f <|> numberSig f <|> inputSig f <|> systemSig f) = none
  tuple : (f == tupleCall || f == dictCall) = false
  address : (f == fromAddress) = false
  none : (f == noneCall) = false
  vectorCall : VectorCall.ofName? f = Option.none
  isNone : (f == isCall) = false
  isNotNone : (f == isNotCall) = false
  bound : misbinding? f = Option.none
  method : missingInPlace f = Option.none
  met : unmetMethod? f = Option.none
  set : (f == setCall) = false
  within : (f == inCall || f == notInCall) = false
  chain : (f == chainMisfit) = false
  falls : (f == fallsCall) = false
  lacks : lackedTrait? f = Option.none
  fault : caseFault? f = Option.none
  turns : f.startsWith "#" = false
  noMethod : calleeMethod f = Option.none
  text : stringMethod f = Option.none
  standard : standardCall f = false
  block : (f == "$finally" || f == "$try" || f == "$cases") = false
  notLiteral : stringLiteralCall f = false
  gather : isGather f = false
  maker : isCopyMaker f = false
  unheld : f.endsWith "}" = false
  pick : pickArg? f = Option.none
  writer : (libraryFunction? f).any (·.1 == reprWriter) = false
  constant : isConstantMaker f = false

/-- Whether `f` is no internal name of an operation of the model
(`OrdinaryCallee`). -/
def ordinaryName (f : Name) : Bool :=
  (stringOp f).isNone && (numInPlaceSig f).isNone && (hashSig f <|> tableSig f <|> numberSig f <|> inputSig f <|> systemSig f).isNone &&
    !(f == tupleCall || f == dictCall) && !(f == fromAddress) && !(f == noneCall) && (VectorCall.ofName? f).isNone && !(f == isCall) && !(f == isNotCall) &&
    (misbinding? f).isNone && (missingInPlace f).isNone && (unmetMethod? f).isNone && !(f == setCall) &&
    !(f == inCall || f == notInCall) && !(f == chainMisfit) &&
    !(f == fallsCall) && (lackedTrait? f).isNone && (caseFault? f).isNone && !f.startsWith "#" &&
    (calleeMethod f).isNone && (stringMethod f).isNone &&
    !standardCall f && !(f == "$finally" || f == "$try" || f == "$cases") && !stringLiteralCall f && !isGather f && !isCopyMaker f && !f.endsWith "}" &&
    (pickArg? f).isNone && !(libraryFunction? f).any (·.1 == reprWriter) && !isConstantMaker f

/-- A name of no internal operation is an ordinary callee. -/
theorem ordinaryName_callee {f : Name} (h : ordinaryName f = true) : OrdinaryCallee f := by
  simp only [ordinaryName, Bool.and_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, ad⟩, e⟩, f⟩, g⟩, h⟩, i⟩, j⟩, k⟩, s⟩, w⟩, t⟩, x⟩, z⟩, y⟩, l⟩, n⟩, o⟩, p⟩, m⟩, q⟩, r⟩, cm⟩, u⟩, pk⟩, rw⟩, ct⟩ := h
  exact ⟨a, b, c, d, ad, e, f, g, h, i, j, k, s, w, t, x, z, y, l, n, o, p, m, q, r, cm, u, pk, rw, ct⟩

/-- A call of a function that is not what `T(copy=x)` stands for makes no copy that an argument takes apart. -/
theorem uncopied_call {f : Name} (other : isCopyMaker f = false) (args : List Expr) : (Expr.call f args).copied? = none := by
  unfold Expr.copied?
  split
  · rename_i e; cases e
  · rename_i e; cases e; simp [other]
  · rfl

/-- A function that is not what `T(copy=x)` stands for gives none of its arguments by itself. -/
theorem givesCopy_none {fd : FunDecl} (other : isCopyMaker fd.name = false) (args : List Interp.Arg) :
    Interp.givesCopy fd args = false := by
  have giver : isGiver fd.name = false := by simp_all [isCopyMaker]
  unfold Interp.givesCopy
  split <;> simp_all

/-- Whether a unary operator is one of `-`, `+`, `~` and `not`, or the test of
a condition: every one but the conversion to a named number type. -/
def noCast : UnOp → Bool
  | .cast _ => false
  | _ => true

/-- An ordinary callee has a name of no internal operation. -/
theorem OrdinaryCallee.named {f : Name} (h : OrdinaryCallee f) : ordinaryName f = true := by
  simp only [ordinaryName, h.string, h.inPlace, h.library, h.tuple, h.address, h.none, h.vectorCall, h.isNone, h.isNotNone, h.bound, h.method,
    h.met, h.set, h.within, h.chain, h.falls, h.lacks, h.fault, h.turns, h.noMethod, h.text, h.standard, h.block, h.notLiteral, h.gather, h.maker, h.unheld, h.pick, h.writer, h.constant]
  rfl

/-- An ordinary callee is no operation on vectors. -/
theorem OrdinaryCallee.vector {f : Name} (h : OrdinaryCallee f) : vectorSig f = Option.none := by
  simp [vectorSig, h.vectorCall]

/-- An ordinary callee breaks no condition of an operation on vectors. -/
theorem OrdinaryCallee.noFault {f : Name} (h : OrdinaryCallee f) : vectorFault f = Option.none := by
  have named : (f == typeMissing) = false := by
    cases same : f == typeMissing with
    | false => rfl
    | true => exact absurd h.standard (by rw [eq_of_beq same]; decide)
  simp [vectorFault, h.vectorCall, named]

/-- The struct that an ordinary callee constructs is the one it finds. -/
theorem OrdinaryCallee.struct {f : Name} (h : OrdinaryCallee f) (prog : Program) :
    calleeStruct prog f = findStruct prog f := by
  simp [calleeStruct, h.turns]

/-- No operation on strings has the signature of an ordinary callee. -/
theorem OrdinaryCallee.stringSig {f : Name} (h : OrdinaryCallee f) : stringSig f = Option.none := by
  simp [Check.stringSig, h.string]

/-- Whether `t` is the type of what a name of a type, or of a method on one, is as a value. -/
def ofTypeName (t : Ty) : Bool := (typeValueOf? t).isSome

/-- Such a type is that of a name of a type, of one without its parameters, or of a method of one. -/
theorem ofTypeName_none {t : Ty} (plain : ofTypeName t = false) :
    openTypeValue? t = none ∧ openMember? t = none ∧ isTypeValueTy t = false := by
  rw [ofTypeName, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at plain
  refine ⟨by simp only [openTypeValue?, plain], ?_, by simp [isTypeValueTy, plain]⟩
  have held : heldMethod? t = none := by
    unfold heldMethod?
    split
    · rename_i s
      simp only [typeValueOf?, Option.map_eq_none_iff, Option.filter_eq_none_iff] at plain
      cases value : typeValue? s with
      | none => rfl
      | some x =>
        have := plain x value
        simp only [isMemberValue, Bool.not_eq_true', Bool.not_eq_false, Bool.or_eq_true, beq_iff_eq] at this
        rcases this with (rfl | rfl) | origin
        · decide +kernel
        · decide +kernel
        · have none : ∀ y ∈ originValues, methodValue? y = Option.none := by decide +kernel
          exact none x (List.contains_iff_mem.mp origin)
    · rfl
  simp [openMember?, held]

/-- An ordinary callee takes no exponent of an in-place power. -/
theorem OrdinaryCallee.exponent {f : Name} (h : OrdinaryCallee f) : exponentSig f = Option.none := by
  have named : (f == exponentCall) = false := by
    cases same : f == exponentCall with
    | false => rfl
    | true => exact absurd h.standard (by rw [eq_of_beq same]; decide)
  simp [exponentSig, named]

/-- A call of a `@fieldwise_init` struct that declares no `__init__` and has no origin
parameters calls its fieldwise initializer, which takes each field `var`. -/
theorem callSig_fieldwise {prog : Program} {f : Name} {sd : StructDecl} (ordinary : OrdinaryCallee f)
    (found : findStruct prog f = some sd) (init : sd.init = none) (fieldwise : sd.fieldwiseInit = true)
    (unheld : refOrigins prog sd.name = [])
    (values : sd.fields.any (ofTypeName ·.2) = false) :
    callSig prog f = .ok ⟨none, sd.fields.map fun (x, t) => ⟨.owned, x, t⟩, .struct sd.name, none, false⟩ := by
  have each : ∀ d ∈ sd.fields, openTypeValue? d.2 = none ∧ openMember? d.2 = none ∧ isTypeValueTy d.2 = false := by
    rw [List.any_eq_false] at values
    exact fun d mem => ofTypeName_none (by simpa using values d mem)
  have opens : sd.fields.findSome? (openNameError? ·.2) = none :=
    List.findSome?_eq_none_iff.mpr fun d mem => by simp [openNameError?, openFunction?, (each d mem).1]
  have members : sd.fields.findSome? (openMember? ·.2) = none :=
    List.findSome?_eq_none_iff.mpr fun d mem => (each d mem).2.1
  have values : sd.fields.any (isTypeValueTy ·.2) = false :=
    List.any_eq_false.mpr fun d mem => by simp [(each d mem).2.2]
  simp only [callSig, ordinary.stringSig, ordinary.inPlace, ordinary.library, ordinary.tuple, ordinary.address, ordinary.none,
    ordinary.vector, ordinary.isNone, ordinary.isNotNone, ordinary.bound, ordinary.method, ordinary.met,
    ordinary.set, ordinary.within, ordinary.chain, ordinary.falls, ordinary.lacks, ordinary.fault, Option.isSome_none, Bool.or_false,
    ordinary.struct, ordinary.exponent, found, init, fieldwise, opens, members, values, ownType, unheld, List.flatMap_nil, heldName, List.isEmpty_nil, ite_true, Bool.false_eq_true, ite_false]
  rfl

/-- A call of a struct that declares an `__init__` takes its parameters
after `self`, and gives a value of the struct if `self` is one. -/
theorem callSig_declaredInit {prog : Program} {f : Name} {sd : StructDecl} {fd : FunDecl}
    (ordinary : OrdinaryCallee f) (found : findStruct prog f = some sd) (init : sd.init = some fd)
    (own : fd.params.head?.elim (.struct sd.name) (·.ty) = .struct sd.name) :
    callSig prog f = .ok ⟨none, fd.params.tail, .struct sd.name, none, false⟩ := by
  simp only [callSig, ordinary.stringSig, ordinary.inPlace, ordinary.library, ordinary.tuple, ordinary.address, ordinary.none,
    ordinary.vector, ordinary.isNone, ordinary.isNotNone, ordinary.bound, ordinary.method, ordinary.met,
    ordinary.set, ordinary.within, ordinary.chain, ordinary.falls, ordinary.lacks, ordinary.fault, Option.isSome_none, Bool.or_false,
    ordinary.struct, ordinary.exponent, found, init, own, ite_self, Bool.false_eq_true, ite_false]
  rfl

theorem funSig_origin (fd : FunDecl) (method : Bool) :
    (funSig fd method).origin = fd.resultOut.elim fd.origin fun _ => none := by
  unfold funSig
  cases fd.resultOut <;> cases method <;> rfl

theorem funSig_generic (fd : FunDecl) (method : Bool) : (funSig fd method).generic = false := by
  unfold funSig
  cases fd.resultOut <;> cases method <;> rfl

/-- The result of a signature is the result type of an `out` parameter that
is the result, and the declared result otherwise. -/
theorem funSig_result (fd : FunDecl) (method : Bool) :
    (funSig fd method).result = fd.resultOut.elim fd.result Param.ty := by
  unfold funSig
  cases fd.resultOut <;> cases method <;> rfl

/-- A function's signature says nothing of its body. -/
theorem funSig_body (fd : FunDecl) (body : List Stmt) (method : Bool) :
    funSig { fd with body } method = funSig fd method := by
  have result : ({ fd with body } : FunDecl).resultOut = fd.resultOut := rfl
  cases method <;> simp only [funSig, result]

/-- A function with no `out` parameter has none that is its result. -/
theorem resultOut_none {fd : FunDecl} (h : ∀ p ∈ fd.params, p.conv ≠ .out) :
    fd.resultOut = none := by
  unfold FunDecl.resultOut
  rw [List.find?_eq_none]
  intro p mem
  simp [h p mem]

/-- The non-method signature keeps all the declared parameters when
the result is not passed through an output parameter. -/
theorem funSig_params_noOut {fd : FunDecl} (h : ∀ p ∈ fd.params, p.conv ≠ .out) :
    (funSig fd false).params = fd.params := by
  simp [funSig, resultOut_none h]

/-- The signature of a function with no `out` parameter is as declared. -/
theorem funSig_of_noOut {fd : FunDecl} (h : ∀ p ∈ fd.params, p.conv ≠ .out) (method : Bool) :
    (funSig fd method).result = fd.result ∧ (funSig fd method).origin = fd.origin := by
  rw [funSig_result, funSig_origin, resultOut_none h]
  exact ⟨rfl, rfl⟩

/-- A callee that names no method is none of a pair. -/
theorem pairedCallee_of_none (among : Name → Option Name) {f : Name} (h : calleeMethod f = none) :
    pairedCallee among f = none := by
  simp [pairedCallee, h]

/-- The arguments of an initializer are evaluated for a callee with no name, which is no method. -/
theorem unnamed_method : calleeMethod "" = none := by
  have turns : "".startsWith "#" = false := by simp
  have name : calleeName "" = "" := by unfold calleeName calleeTurns; simp [turns]
  have split : "".splitOn "." = [""] := by
    rw [show "".splitOn "." = String.splitOnAux "" "." 0 0 0 [] from rfl, String.splitOnAux, ite_eq_left (show String.Pos.Raw.atEnd "" 0 = true by decide +kernel)]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, show String.Pos.Raw.extract "" 0 0 = "" by decide +kernel]
  unfold calleeMethod
  simp only [name, show "".startsWith "~" = false by simp, show "".contains '[' = false by simp, Bool.false_eq_true, ite_false, split]

/-- A callee that names no method reads no getter late. -/
theorem lateGetter_of_none (prog : Program) {f : Name} (h : calleeMethod f = none) : lateGetter prog f = false := by
  simp [lateGetter, pairedMethod, pairedCallee_of_none setterFor h]

/-- An ordinary callee names no method: its arguments stand in the places
of their parameters, it is resolved before they are checked, and it is
neither a getter that is read late nor a setter. -/
theorem OrdinaryCallee.unturned {f : Name} (h : OrdinaryCallee f) : calleeTurns f = ([], f) := by
  simp [calleeTurns, h.turns]
theorem OrdinaryCallee.early {f : Name} (h : OrdinaryCallee f) : resolvedEarly f = true := by
  simp [resolvedEarly, h.noMethod]
theorem OrdinaryCallee.notLate {f : Name} (h : OrdinaryCallee f) (prog : Program) : lateGetter prog f = false :=
  lateGetter_of_none prog h.noMethod
theorem OrdinaryCallee.notSetter {f : Name} (h : OrdinaryCallee f) : setterCallee f = false := by
  simp [setterCallee, pairedCallee_of_none getterFor h.noMethod]

end MojoGrimoire.Check
