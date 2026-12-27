import MojoGrimoireProofs.Check.EnvCases

/-!
The methods that the operators call have the name of no internal operation of
the model. The split of a name at a character recurses on the text's
length, which the kernel does not evaluate, so it is evaluated with a bound.
-/

namespace MojoGrimoire.Check
open MojoGrimoire.Core

/-- `String.splitOnAux` with at most `n` steps. -/
def splitWithin (n : Nat) (s sep : String) (b i j : String.Pos.Raw) (r : List String) : Option (List String) :=
  match n with
  | 0 => none
  | n + 1 =>
    if i.atEnd s then
      some (b.extract s i :: r).reverse
    else if i.get s == j.get sep then
      if (j.next sep).atEnd sep then
        splitWithin n s sep (i.next s) (i.next s) 0 (b.extract s ((i.next s).unoffsetBy (j.next sep)) :: r)
      else splitWithin n s sep b (i.next s) (j.next sep) r
    else splitWithin n s sep b ((i.unoffsetBy j).next s) 0 r

theorem splitWithin_eq {n : Nat} {s sep : String} {b i j : String.Pos.Raw} {r l : List String}
    (h : splitWithin n s sep b i j r = some l) : String.splitOnAux s sep b i j r = l := by
  induction n generalizing b i j r with
  | zero => cases h
  | succ n ih =>
    rw [String.splitOnAux]
    unfold splitWithin at h
    split at h
    · next ended =>
      simp only [ended, ↓reduceIte]
      exact Option.some.inj h
    · next ended =>
      simp only [ended]
      split at h
      · next same =>
        simp only [same, ↓reduceIte]
        split at h
        · next last => simp only [last, ↓reduceIte]; exact ih h
        · next last => simp only [last]; exact ih h
      · next same => simp only [same]; exact ih h

/-- What a text is split into, by the bounded split. -/
theorem splitOn_within {s sep : String} {l : List String} (filled : (sep == "") = false)
    (h : splitWithin 40 s sep 0 0 0 [] = some l) : s.splitOn sep = l := by
  rw [String.splitOn, filled]
  exact splitWithin_eq h

/-- A name with no `/` stands for no fault of a pattern. -/
theorem caseFault_whole {f : Name} (slash : f.splitOn "/" = [f]) : caseFault? f = none := by
  simp [caseFault?, slash]

/-- The method that a binary operator calls is an ordinary callee. -/
theorem binaryMethod_ordinary (op : BinOp) : OrdinaryCallee (binaryMethod op) := by
  have dollar : (binaryMethod op).splitOn "$" = [binaryMethod op] :=
    splitOn_within (by decide +kernel) (by cases op <;> decide +kernel)
  have dot : (binaryMethod op).splitOn "." = [binaryMethod op] :=
    splitOn_within (by decide +kernel) (by cases op <;> decide +kernel)
  have slash : (binaryMethod op).splitOn "/" = [binaryMethod op] :=
    splitOn_within (by decide +kernel) (by cases op <;> decide +kernel)
  have turned : calleeName (binaryMethod op) = binaryMethod op := by cases op <;> decide +kernel
  have direct : (binaryMethod op).startsWith "~" = false := by cases op <;> decide +kernel
  have inPlace : numInPlaceSig (binaryMethod op) = none := by simp [numInPlaceSig, numInPlaceOp, dollar]
  have bracket : (binaryMethod op).contains '[' = false := by
    rw [String.contains_char_eq]
    cases op <;> decide +kernel
  have noMethod : calleeMethod (binaryMethod op) = none := by
    simp only [calleeMethod, turned, direct, bracket, Bool.false_eq_true, ite_false, dot]
  refine ordinaryName_callee ?_
  simp only [ordinaryName, inPlace, noMethod, caseFault_whole slash, Option.isNone_none, Bool.and_true]
  cases op <;> decide +kernel

/-- A name with none of `$`, `.` and `/` that no operation of the model has is an
ordinary callee. -/
theorem ordinary_of_plain {f : Name} (dollar : f.splitOn "$" = [f]) (dot : f.splitOn "." = [f])
    (slash : f.splitOn "/" = [f])
    (turned : calleeName f = f) (direct : f.startsWith "~" = false) (bracket : decide ('[' ∈ f.toList) = false)
    (rest : ((stringOp f).isNone && (hashSig f <|> tableSig f <|> numberSig f <|> inputSig f <|> systemSig f).isNone &&
      !(f == tupleCall || f == dictCall) && !(f == fromAddress) && !(f == noneCall) && (VectorCall.ofName? f).isNone && !(f == isCall) && !(f == isNotCall) &&
      (misbinding? f).isNone && (missingInPlace f).isNone && (unmetMethod? f).isNone && !(f == setCall) &&
      !(f == inCall || f == notInCall) && !(f == chainMisfit) && !(f == fallsCall) && (lackedTrait? f).isNone && !f.startsWith "#" &&
      (stringMethod f).isNone &&
      !standardCall f && !(f == "$finally" || f == "$try" || f == "$cases") && !stringLiteralCall f && !isGather f && !isCopyMaker f && !f.endsWith "}" && (pickArg? f).isNone &&
      !(libraryFunction? f).any (·.1 == reprWriter) && !isConstantMaker f) = true) :
    OrdinaryCallee f := by
  have inPlace : numInPlaceSig f = none := by simp [numInPlaceSig, numInPlaceOp, dollar]
  rw [← String.contains_char_eq] at bracket
  have noMethod : calleeMethod f = none := by
    simp only [calleeMethod, turned, direct, bracket, Bool.false_eq_true, ite_false, dot]
  refine ordinaryName_callee ?_
  simp only [ordinaryName, inPlace, noMethod, caseFault_whole slash, Option.isNone_none, Bool.and_true]
  exact rest

/-- The name of a list's type names no form that the checker treats apart. -/
theorem list_ordinary : OrdinaryCallee "List" :=
  ordinary_of_plain (splitOn_within (by decide +kernel) (by decide +kernel))
    (splitOn_within (by decide +kernel) (by decide +kernel))
    (splitOn_within (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- `len` is an ordinary name. -/
theorem len_ordinary : OrdinaryCallee "len" :=
  ordinary_of_plain (splitOn_within (by decide +kernel) (by decide +kernel))
    (splitOn_within (by decide +kernel) (by decide +kernel))
    (splitOn_within (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- `print` is an ordinary name. -/
theorem print_ordinary : OrdinaryCallee "print" :=
  ordinary_of_plain (splitOn_within (by decide +kernel) (by decide +kernel))
    (splitOn_within (by decide +kernel) (by decide +kernel))
    (splitOn_within (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- `append` is an ordinary name. -/
theorem append_ordinary : OrdinaryCallee "append" :=
  ordinary_of_plain (splitOn_within (by decide +kernel) (by decide +kernel))
    (splitOn_within (by decide +kernel) (by decide +kernel))
    (splitOn_within (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- `pop` is an ordinary name. -/
theorem pop_ordinary : OrdinaryCallee "pop" :=
  ordinary_of_plain (splitOn_within (by decide +kernel) (by decide +kernel))
    (splitOn_within (by decide +kernel) (by decide +kernel))
    (splitOn_within (by decide +kernel) (by decide +kernel)) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

end MojoGrimoire.Check
