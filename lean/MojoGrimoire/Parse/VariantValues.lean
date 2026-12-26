import MojoGrimoire.Check.ByteLength
import MojoGrimoire.Core.Comptime
import MojoGrimoire.Parse.SequenceCalls
import MojoGrimoire.Parse.TupleTypes
import MojoGrimoire.Parse.VariantTypes

/-!
What a program does with the value of a variant (#2059).

`v[T]` is the place of the value that `v` holds, which stops the program
when that value is of another type. The methods that take types in brackets,
such as `v.isa[T]()`, stand for one method for each type (`variantMethod`).
A type that is not one of the variant's is an error of its instantiation.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The type that the expression `e` in brackets names, if it is one: a type's
name there may be read as a value (`typeValue?`). -/
def typeOperand? (prog : Program) (e : Expr) : Option Ty :=
  let named (x : Name) : Option Ty :=
    if x.endsWith "]" then ((appliedArguments prog ("Variant[" ++ x ++ "]")).getD []).head? else some (namedType x)
  let t := match e with
    | .place (.var x) => named x
    | .call f [] => (typeValue? f).bind named
    | .place (.index (.var _) (.list t [])) | .call "$type" [.list t []] => some t
    | _ => none
  t.map fun t => Ty.withTuples prog (Ty.bindBuiltin prog t)

/-- What stands for something in brackets, or an argument, that is no type or not the one
that the method takes. -/
def notAType : Expr := .list (.list (literalTy 0)) []

/-- The place `v[T]` of the value in the variant `p` of the type `t`, where
`i` is what stands in the brackets, and its type. A variable there is no type. -/
def variantPlace? (prog : Program) (env : TyEnv) (p : Place) (t : Option Ty) (i : Thunk Expr) : Option (Place × Ty) := do
  let ts ← variantTypes? prog (← t)
  match i.get with
  | .int _ | .str _ | .bool _ => return (.deref "$refVariant" notAType, .unknown)
  | .call "$none" [] => return (.deref "$refVariant" notAType, .unknown)
  | .call f _ =>
    if (misbinding? f).isSome then return (.deref "$refVariant" (.call f []), .unknown)
    -- `List` alone has no type of elements.
    if (openTypeValue? (.struct f)).isSome then return (.deref "$refVariant" notAType, .unknown)
  | .place (.var "None") | .place (.var "List") | .place (.var "Dict") => return (.deref "$refVariant" notAType, .unknown)
  | .place (.var x) => if (env.lookup x).isSome then return (.deref "$refVariant" (.call (CaseFault.value x).callee []), .unknown)
  | _ => pure ()
  let u ← typeOperand? prog i.get
  pure (if ts.contains u then .index (.field p (variantField (ts.findIdx (· == u)))) (.int 0)
    else .deref "$refVariant" (otherType u), u)

/-- The parts of the text `[a, b]` of brackets between its commas. -/
def bracketTexts (s : String) : List String :=
  let step (st : Nat × List (List Char)) (c : Char) : Nat × List (List Char) :=
    let depth := if c == '[' || c == '(' then st.1 + 1 else if c == ']' || c == ')' then st.1 - 1 else st.1
    if c == ',' && st.1 == 0 then (depth, [] :: st.2)
    else (depth, match st.2 with | cs :: rest => (c :: cs) :: rest | [] => [[c]])
  if s.length ≤ 2 then [] else
  (((s.drop 1).dropEnd 1).toString.toList.foldl step (0, [[]])).2.reverse.map fun cs =>
    (String.ofList cs.reverse).trimAscii.toString

/-- What stands in brackets after the method `m` of a variant for its parameters
(`variantParameters`), given in order or by name, or why it does not bind. -/
def variantBrackets (g : Name) (text : String) : Except Misbinding (List (Option String)) := do
  let params := variantParameters g
  let parts := (bracketTexts text).map fun part => match part.splitOn "=" with
    | [x, t] => if params.contains x.trimAscii.toString || t.contains ']' == false then (some x.trimAscii.toString, t.trimAscii.toString) else (none, part)
    | _ => (none, part)
  if parts.length > params.length then throw .extra
  if let some x := (parts.filterMap (·.1)).find? (!params.contains ·) then throw (.unexpected x)
  return params.zipIdx.map fun (x, i) => (parts.lookup (some x)) <|> ((parts[i]?).filter (·.1.isNone)).map (·.2)

/-- Names of types that are none without their own arguments in brackets. -/
def openGenerics : List Name := ["List", "Array", "Dict", "Set", "Optional", "Tuple", "Variant", "Deque", "Counter", "SIMD"]

/-- The types that the method `m` of a variant is called for, in brackets or of
the argument that has the type, one of `typed`: the value or the function that
gives or takes it. The name of the method is without them. What stands in brackets and is no
type is an error. -/
def variantArguments (prog : Program) (env : TyEnv) (m : Name) (typed : Thunk (List (Expr × Option Ty))) :
    Name × Except Expr (List Ty) :=
  let g := (m.takeWhile (· != '[')).toString
  let given : Option Ty := do
    let (e, t) ← typed.get.head?
    match g, t with
    | "deinit_with", some (.fn (.cons _ _ u _) ..) => u
    | "deinit_with", _ => Ty.unknown
    | "set", some (.fn _ u _) => if (splitKeyword e).1 == some "init_with" then u else materialized (splitKeyword e).2 t
    | "set", _ | "replace", _ | "unsafe_replace", _ => materialized (splitKeyword e).2 t
    | _, _ => none
  let type (text : String) : Except Expr Ty :=
    if text == "None" || openGenerics.contains text then .error notAType else
    if (env.lookup text).isSome then .error (.call (CaseFault.value text).callee []) else
    .ok <| (((appliedArguments prog ("Variant[" ++ text ++ "]")).getD []).head?).getD (.struct text)
  (g, do
    let parts ← (variantBrackets g (m.drop g.length).toString)|>.mapError fun why => .call (misboundCallee why) []
    (parts.zip (variantParameters g)).mapM fun
      | (some text, _) => type text
      | (none, x) => match if x == "Tout" then none else given with
        | some t => .ok t
        | none => .error (.call (misboundCallee (.missing x)) []))

/-- What `V.__init__[T](x)` makes of the inferred arguments `args`, where `t` is the type
`V` of variants and `m` the name of the method with its brackets: a variant that
holds `x`, which is a `T` or a number written out. -/
def chosenInit? (prog : Program) (env : TyEnv) (t : Ty) (m : Name) (args : List (Expr × Option Ty)) :
    Option Expr := do
  let ts ← variantTypes? prog t
  guard (m.startsWith "__init__[")
  let failed := Expr.call (noMatchName (methodCallee (typeName t) "__init__")) []
  match (variantArguments prog env m (Thunk.mk fun _ => [])).2, args.map fun r => (splitKeyword r.1, r.2) with
  | .ok [u], [((x, e), v)] =>
    if x.any (· != "value") then failed else
    if !ts.contains u then otherType u else
    if materialized e v == some u then Expr.call (typeName t) [borrowedTransfer (given u (e, v)).1] else
    if (u matches .num _) && (literalNumber? e).isSome then Expr.call (typeName t) [.call (Print.tyText u) [e]] else failed
  | .error e, _ => if m.contains ',' then failed else e
  | _, _ => failed

/-- The call of the method `m` of the variant `p` of the type `pt` that is no
call of a method of its struct: `unsafe_get`, which gives the place of the
value, `deinit_with`, which passes the value to a function that ends it, `is_type_supported`, which the type
answers, and one for a type that the variant does not have. -/
def variantCall? (prog : Program) (env : TyEnv) (p : Place) (pt : Option Ty) (m : Name)
    (typed : Thunk (List (Expr × Option Ty))) : Option (Expr × Option Ty) := do
  let static := pt.isNone
  let pt := pt <|> match p with
    | .var x => if isVariantName x && (env.lookup x).isNone then some (.struct x) else none
    | _ => none
  let ts ← variantTypes? prog (← pt)
  guard (isVariantMethod m)
  let (g, us) := variantArguments prog env m typed
  let args := typed.get
  let named := args.filterMap fun r => (splitKeyword r.1).1
  let fixed := !static && !env.mutableAt prog (.place p)
  if g == "set" && (args.length != 1 || named.any (· != "init_with") || fixed) then
    return (.call (methodCallee (typeName (← pt)) (operatorNoMatch g)) [], some .noneType)
  -- A function given for a type written in brackets fits no overload.
  if g == "set" && named == ["init_with"] && m != g then
    return (.call (methodCallee (typeName (← pt)) (operatorNoMatch g)) [], some .noneType)
  if static && g != "is_type_supported" then return (.call (misboundCallee (.missing "self")) [], none)
  let us ← match us with
    | .ok us => some us
    | .error e => return (e, none)
  let result : Ty := match g with
    | "isa" | "is_type_supported" => .bool
    | "set" | "deinit_with" => .noneType
    | _ => us.getLastD .unknown
  if let some u := us.find? (annotationErrorIn prog true · |>.isSome) then return (.list (.list u) [], some result)
  if g == "is_type_supported" then return (.bool (us.all ts.contains), some .bool)
  if g == "deinit_with" then
    let [(f, some (.fn (.cons _ conv u .nil) .noneType .plain))] := args | return (notAType, some result)
    if us != [u] then return (notAType, some result)
    if !ts.contains u then return (otherType result, some result)
    let m := variantMethod (if conv == .read then "$deinitRead" else g) [ts.findIdx (· == u)]
    return (.method p m [borrowedTransfer f], some result)
  -- `None` is no `NoneType`, and neither is what a call without a result gives.
  if let (true, [(e, some .noneType)]) := (g == "set" && named.isEmpty, args) then
    if e matches .place (.var "None") | .call .. | .method .. then return (otherType result, some result)
  if !us.all ts.contains then return (otherType result, some result)
  if named == ["init_with"] then
    return (.method p (variantMethod "$setWith" (us.map fun u => ts.findIdx (· == u))) (args.map fun r => (splitKeyword r.1).2), some result)
  guard (g == "unsafe_get")
  let (q, u) ← variantPlace? prog env p pt (Thunk.mk fun _ => typeValue result)
  pure (.place q, some u)

/-- The name of the method `m` called on a value of the type `pt` with the
arguments `args`: one of a variant for the types that it is called for
(`variantArguments`), `deinit_with` of a deque or a linked list for a function that
borrows the element, and otherwise as `sequenceMethodName` and
`sizedMethodName` give it. -/
def typedMethodName (prog : Program) (env : TyEnv) (pt : Option Ty) (m : Name) (args : List Expr)
    (typed : Thunk (List (Expr × Option Ty))) : Name :=
  match pt.bind (variantTypes? prog) with
  | some ts =>
    if !isVariantMethod m then m else
    match variantArguments prog env m typed with
    | (g, .ok us) => variantMethod g (us.map fun u => ts.findIdx (· == u))
    | (g, .error _) => g
  | none =>
    if m == "deinit_with" && pt.any isSequenceTy && typed.get.any fun r => r.2 matches some (.fn (.cons _ .read ..) ..) then "$deinitRead"
    else sizedMethodName prog pt (sequenceMethodName pt m args typed)

end MojoGrimoire.Parse
