import MojoGrimoire.Core.AtomicRules
import MojoGrimoire.Core.MadeCopies
import MojoGrimoire.Print.Nested
import MojoGrimoire.Print.Number
import MojoGrimoire.Parse.Stmt
import MojoGrimoire.Print.Type
import MojoGrimoire.Core.Dict
import MojoGrimoire.Check.NumberCalls
import MojoGrimoire.Check.PointerMethods

/-! Printing places and expressions at their source precedence. -/

namespace MojoGrimoire.Print

open MojoGrimoire.Core MojoGrimoire.Parse

/-- The type of the view `e` when it is one of no elements (`Parse.emptyView?`), with the origin named. -/
def emptyViewTy? : Expr → Option Ty
  | .method (.deref "$refPointer" (.list (.listIter u (.pointer k o)) [.call f _])) m [.int 0] =>
    if f == Check.fromAddress && m == Check.spanMethod then some (.listIter u (.held k o)) else none
  | _ => none

/-- The text of the ordering whose number has the text `k`, or of any other expression (#2069). -/
def orderingText (k : String) : String :=
  ((orderings.find? (toString ·.2 == k)).map ("Ordering." ++ ·.1)).getD k

/-- The text of the operation `m` of an `Atomic` after its receiver, with the arguments of the
texts `args`, of which the orderings come first (#2069). -/
def orderedText (m : Name) (args : List String) : String :=
  let (orders, args) := if m == "compare_exchange" then
      ("success_ordering=" ++ orderingText (args.headD "") ++ ", failure_ordering=" ++ orderingText (args.getD 1 ""), args.drop 2)
    else ("ordering=" ++ orderingText (args.headD ""), args.tail)
  s!"{m}[{orders}](" ++ ", ".intercalate args ++ ")"

/-- The text of a call of the method `m` of the receiver `r` with arguments
of the texts `args`. A slice is written as one, and the value of an
assignment to one, which the program does not keep, as `None`. -/
def methodText (r : String) (m : Name) (args : List String) : String :=
  if let some m := orderedForm? m then r ++ "." ++ orderedText m args else
  let slice (s : Slice) := indexedText r ++ "[" ++ ":".intercalate (partTexts s.parts args) ++ "]"
  match sliceOf m, storeOf m with
  | some s, _ => slice s
  | _, some s => slice s ++ " = None"
  | _, _ => r ++ "." ++ m ++ "(" ++ ", ".intercalate args ++ ")"

/-- The text of the dictionary literal whose keys and then whose values have
the texts `args`. -/
def pairsText (args : List String) : String :=
  let n := args.length / 2
  "{" ++ ", ".intercalate (((args.take n).zip (args.drop n)).map fun (k, v) => k ++ ": " ++ v) ++ "}"

/-- The types of the library a construction of which fits no initializer as soon
as it is read. -/
def misfitNames : List Name := "Optional" :: "Tuple" :: "Set" :: "Counter" :: "Atomic" :: "Variant" :: "StaticTuple" :: "IndexList" :: Parse.collectionNames

/-- The text of the callee `f`: the method of a struct whose origins the call gives has them in brackets,
`V[origin_of(a)].make`. -/
def calleeText (f : Name) : String :=
  match calleeMethod f with
  | some (s, m, false) => if (heldParts s).2.isEmpty then f else tyText (.struct s) ++ "." ++ m
  | _ => f

/-- The text of the call `f` with arguments of the texts `args`. A construction
that fits no initializer is written with keywords that no initializer has, or with too few
arguments in brackets. A `fence` has its ordering in brackets. -/
def callText (f : Name) (args : List String) : String :=
  if f == Check.numberCallee "fence" (.int .int) then
    s!"fence[{orderingText (args.headD "")}](" ++ ", ".intercalate args.tail ++ ")" else
  match misfitNames.find? (noMatchName · == f) with
  | some g => g ++ (if ["Atomic", "Set", "Counter", "Optional", "Tuple"].contains g then " [Int](" else "(") ++ ", ".intercalate (args.zipIdx.map fun (a, i) => s!"none{i}={a}") ++ ")"
  | none =>
    let f := (shortNames.find? (noMatchName ·.1 == f)).elim (calleeText f) fun (g, t) => g ++ "[" ++ t ++ "]"
    f ++ "(" ++ ", ".intercalate args ++ ")"

/-- What the cast `m` of a pointer has in its brackets when it makes one of
the type `t` (`MojoGrimoire.Parse.pointerCast`). -/
def castText (m : Name) : Ty → String
  | .listIter t (.pointer k o) =>
    if m == "unsafe_bitcast" then tyText t else
    if m == "unsafe_origin_cast" then originText k o else
    if k == .changing then "True" else "False"
  | t => tyText t

/-- The name of the function that gives the size `m` of a type
(`MojoGrimoire.Check.layoutMethods`), if it is one. -/
def layoutName? (m : Name) : Option Name := (Check.layoutMethods.find? (·.2 == m)).map (·.1)

/-- The text of a t-string whose arguments have the texts `texts`, its number first:
a brace of its own is written twice, and a hole that starts with one has a blank
before it. -/
def templateText (texts : List String) : String :=
  let double (s : String) := s.foldl (fun acc c => if c == '{' || c == '}' then (acc.push c).push c else acc.push c) ""
  let part : String × Nat → String
    | (s, i) => if i % 2 == 1 then (if s.startsWith "{" then "{ " else "{") ++ s ++ "}" else double ((s.drop 1).dropEnd 1).toString
  "t\"" ++ String.join ((texts.drop 1).zipIdx.map part) ++ "\""

mutual
/-- The text of a place. `transferred p` is `p^`, which is a place only
when a field or a method follows it. -/
def placeText : Place → String
  | .var x => x
  | .field p f => placeText p ++ "." ++ f
  -- The written type is the whole subscript on a local collection name. The
  -- space after one such as `Set` keeps it from needing its import (`usesGeneric`).
  | .index (.var "List") (.list t@(.list _) [])
  | .index (.var "Array") (.list t@(.array ..) []) => tyText t
  | .index p i => indexedText (placeText p) ++ (match p with
      | .var g => if Parse.importedGenerics.contains g then " " else ""
      | _ => "") ++ "[" ++ exprText 0 i ++ "]"
  | .transferred p => placeText p ++ "^"
  -- The point of a number would join the member's.
  | .deref _ (.int k) => "(" ++ intText k ++ ")"
  | .deref _ (.num x) => "(" ++ numberText 0 x ++ ")"
  -- The dot after a number would be read as part of it.
  | .deref _ e => parenIf (e matches .int _ | .num _) (exprText 13 e)

/-- The text of an expression that stands where the grammar reads an
expression of precedence `ctx` or tighter: in parentheses when it binds
looser. `ctx` 0 is a position that any expression may fill, such as an
argument or an index. -/
def exprText (ctx : Nat) : Expr → String
  | .int k => parenIf (k < 0 && ctx > 11) (intText k)
  | .num x => numberText ctx x
  | .bool b => if b then "True" else "False"
  | .str s => stringText s
  | .place p => placeText p
  | .transfer p => parenIf (ctx > 0) (placeText p ++ "^")
  | .copy p => placeText p ++ ".copy()"
  | .call "$expected()" (.str c :: args) => "." ++ c ++ "(" ++ argsText args ++ ")"
  | .call "$chain" (e :: links) => parenIf (ctx > binOpPrec .eq) (exprText (binOpPrec .eq) e ++ linksText links)
  | .call "$assign" [a, b] => "(" ++ exprText 1 a ++ " := " ++ exprText 1 b ++ ")"
  | .call "$layout" args | .call "$braces" args => "{" ++ argsText args ++ "}"
  | .call "$span" (.list t [] :: args) => tyText t ++ "(" ++ argsText args ++ ")"
  | .call "$set" [a, b] => exprText 0 a ++ " = " ++ exprText 0 b
  | .call f [a, b] =>
    if f == noOperator then parenIf (ctx > 0) (exprText 0 a ++ " var " ++ exprText 0 b)
    else if f == isCall || f == isNotCall || f == inCall || f == notInCall then
      let (l, r) := operandPrecs .eq
      parenIf (ctx > binOpPrec .eq)
        (exprText l a ++ (if f == isCall then " is " else if f == inCall then " in "
          else if f == notInCall then " not in " else " is not ") ++ exprText r b)
    else if f == tupleCall then "(" ++ exprText 0 a ++ ", " ++ exprText 0 b ++ ")"
    else if f == elementsPart then "[" ++ exprText 0 a ++ ", " ++ exprText 0 b ++ "]"
    else if f == setCall || f == namedBraces || f == layoutCall then "{" ++ exprText 0 a ++ ", " ++ exprText 0 b ++ "}"
    else if f == counterCall then "Counter(" ++ exprText 0 a ++ ", " ++ exprText 0 b ++ ")"
    else if f == dequeCall then "Deque(" ++ exprText 0 a ++ ", " ++ exprText 0 b ++ ")"
    else if f == linkedListCall then "LinkedList(" ++ exprText 0 a ++ ", " ++ exprText 0 b ++ ")"
    else if f == setTypeCall then "Set(" ++ exprText 0 a ++ ", " ++ exprText 0 b ++ ")"
    else if f == indicesCall then exprText 0 a ++ ", " ++ exprText 0 b
    else if f == dictCall then pairsText [exprText 0 a, exprText 0 b]
    else if let some s := sliceOf f then ":".intercalate (partTexts s.parts [exprText 0 a, exprText 0 b])
    else if f == templateCall then templateText [exprText 0 a, exprText 0 b]
    else callText f [exprText 0 a, exprText 0 b]
  | .call "$slice" [a, b, c] => sliceText [exprText 0 a, exprText 0 b, exprText 0 c]
  | .call "$if" [c, a, b] =>
    parenIf (ctx > 0) (exprText 1 a ++ " if " ++ exprText 1 c ++ " else " ++ exprText 0 b)
  -- A name declared where a value stands, which the checker rejects.
  | .call "$var" [e] => "(var " ++ exprText 14 e ++ ")"
  | .call "$ref" [e] => "(ref " ++ exprText 14 e ++ ")"
  -- The part `*p` of a list pattern in a comprehension.
  | .call "$star" [e] => "*" ++ exprText 14 e
  -- A name after `*` outside a list, and `var` between two operands, which no type has.
  | .call "$operator" [e] => "*" ++ exprText 14 e
  | .call "$comp" [e] =>
    let (element, clauses) := compText e
    if compMethod e == "append" then "[" ++ element ++ clauses ++ "]" else "{" ++ element ++ clauses ++ "}"
  | .call "$ct" [e] => "comptime (" ++ exprText 0 e ++ ")"
  | .call "$param" [.int c, .str x, t, d] => headParamText c x (exprText 0 t) (some (exprText 0 d))
  | .call "$param" [.int c, .str x, t] => headParamText c x (if t matches .call _ [.list .unknown _] then "" else exprText 0 t) none
  | .call "$bracket" [.int k, .str x, .call _ bs, .call _ [.list t []], d] =>
    bracketParamText ((kindOrder[k.toNat]?).getD .either) x (bs.filterMap Expr.text?) t (some (exprText 0 d))
  | .call "$bracket" [.int k, .str x, .call _ bs, .call _ [.list t []]] =>
    bracketParamText ((kindOrder[k.toNat]?).getD .either) x (bs.filterMap Expr.text?) t none
  | .call "$lambda" [body, _, .call _ ks, _, .call _ ps, slash, star, raises, .call _ cs, .bool closed, .call _ os, .bool byRef, t] =>
    let result := if t matches .call _ [.list .unknown _] then "" else headResultText os byRef (exprText 0 t)
    parenIf (ctx > 0) ("lambda " ++ headBrackets ks (argTexts ks) ++ "(" ++ markedText slash star (argTexts ps) ++ ")" ++ ((exprRaising? raises).elim "" raisingText) ++
      capturesText closed (cs.zip (argTexts cs)) ++ result ++ ": " ++ exprText 0 body)
  | .call "$type" [.list t []] => insideText t (tyText t)
  | .call "$late" [e] => "var " ++ exprText 0 e
  | .call "$expected" [.str x] => "." ++ x
  -- A number by itself stands for the ordering that a program names.
  | .call "$ordering" [e] => if e matches .int _ then "(" ++ exprText 0 e ++ ")" else exprText 0 e
  | .call "$value" [e] => exprText ctx e
  | .call f args =>
    if let some t := makerText? f then t ++ argsText args ++ ")"
    else if f == tupleCall then "(" ++ argsText args ++ (if args.length == 1 then ",)" else ")")
    else if f == unpackCall then "*" ++ argsText args
    else if let some x := keywordName? f then (if x == keywordsMark then x else x ++ "=") ++ argsText args
    else if f == elementsPart then "[" ++ argsText args ++ "]"
    else if f == setCall then "{" ++ argsText args ++ "}"
    else if f == typeMissing then "Variant(0)"
    else if let some t := [(counterCall, "Counter"), (dequeCall, "Deque"), (linkedListCall, "LinkedList"), (bitSetCall, "BitSet"), (setTypeCall, "Set")].lookup f then
      t ++ "(" ++ argsText args ++ ")"
    else if let some (t, names) := keywordMaker? f then
      t ++ "(" ++ ", ".intercalate ((names.zip (argTexts args)).map fun (x, e) => x ++ "=" ++ e) ++ ")"
    else if f == indicesCall || f == asIndexCall then argsText args
    else if f == dictCall then pairsText (argTexts args)
    else if let some s := sliceOf f then ":".intercalate (partTexts s.parts (argTexts args))
    else if f == Parse.ellipsisType then "..."
    else if f == templateCall then templateText (argTexts args)
    else if let some t := anyLengthOf? f then
      (if args matches [.place _] then argsText args else "(" ++ argsText args ++ ")") ++ s!".cast[DType.{t.dtypeName}]()"
    else if fillingFunctions.contains f then
      let (inside, given) := (argTexts args).partition (·.startsWith "[")
      let inside := inside.map fun s => (s.drop 1).toString.replace "]=" "="
      f ++ (if inside.isEmpty then "" else "[" ++ ", ".intercalate inside ++ "]") ++ "(" ++ ", ".intercalate given ++ ")"
    else callText f (argTexts args)
  | .method (.deref x (.list t es)) m [] =>
    match (if m == Check.newMethod then some Core.bareAllocation else layoutName? m), t with
    | some f, .listIter u _ => s!"{f}[{tyText u}]()"
    | _, _ => methodText (placeText (.deref x (.list t es))) m []
  | .method (.deref x (.list t es)) m (n :: alignment) =>
    if let some v := emptyViewTy? (.method (.deref x (.list t es)) m (n :: alignment)) then tyText v ++ "()" else
    let aligned := match alignment with
      | [a] => ", alignment=" ++ exprText 0 a
      | extra => String.join ((argTexts extra).map (", " ++ ·))
    match t with
    | .listIter u _ =>
      if m == Check.newMethod then s!"{Core.bareAllocation}[{tyText u}]({exprText 0 n}{aligned})"
      else if m == Check.stackMethod then s!"unsafe_stack_allocation[{exprText 0 n}, {tyText u}{aligned}]()"
      else methodText (placeText (.deref x (.list t es))) m (argTexts (n :: alignment))
    | _ => methodText (placeText (.deref x (.list t es))) m (argTexts (n :: alignment))
  | .method p m args =>
    -- A struct whose origins the call gives, `V[origin_of(a)].make(p)`.
    let receiver := match p with
      | .var s => if (heldParts s).2.isEmpty then placeText p else tyText (.struct s)
      | _ => placeText p
    methodText receiver m (argTexts args)
  | .unary .neg a => parenIf (ctx > 11) ("-" ++ exprText 11 a)
  | .unary .pos a => parenIf (ctx > 11) ("+" ++ exprText 11 a)
  | .unary .not a => parenIf (ctx > 3) ("not " ++ exprText 3 a)
  | .unary .truth a => exprText ctx a
  | .unary .invert a => parenIf (ctx > 11) ("~" ++ exprText 11 a)
  | .unary (.cast t) a => t.name ++ "(" ++ exprText 0 a ++ ")"
  | .binary op a b =>
    let (l, r) := operandPrecs op
    parenIf (ctx > binOpPrec op) (exprText l a ++ " " ++ binOpText op ++ " " ++ exprText r b)
  -- Before inference only a literal leaves the type unknown.
  | .list .unknown es => "[" ++ argsText es ++ "]"
  -- A view whose type is written before what it is made of (`Parse.heldView`).
  | .list t [.method (.deref "$refHeld" (.call "Span" args)) "$hold" []] => tyText t ++ "(" ++ argsText args ++ ")"
  | .list t [.method p m []] =>
    if m == Check.viewHeld && (match p with | .deref _ e => (emptyViewTy? e).isSome | _ => false) then tyText t ++ "()"
    else if Check.castMethods.contains m then s!"{placeText p}.{m}[{castText m t}]()"
    else tyText t ++ "(" ++ methodText (placeText p) m [] ++ ")"
  -- A call of an operation of the type `t` (`Parse.appliedCall`).
  | .list t [.call f args] =>
    if f.startsWith staticMark then methodText (tyText t) (operationName (f.drop staticMark.length).toString) (argTexts args)
    else if f == Check.fromAddress then s!"{tyText t}.{Check.danglingName}()"
    else if (match t with | .struct s => heldStruct s == f || s == "Self" | _ => false) then
      -- The type of the struct itself, which its own members name `Self`. Brackets that
      -- leave all open tell the type from a call of the struct.
      tyText t ++ (if !Check.holdsPointer t || (tyText t).endsWith "]" then "" else "[...]") ++ "(" ++ argsText args ++ ")"
    else madeText t [.call f args] ++ "(" ++ exprText 0 (.call f args) ++ ")"
  | .list t es => madeText t es ++ "(" ++ argsText es ++ ")"
  | .listInit t args => "List[" ++ tyText t ++ "](" ++ argsText args ++ ")"
  | .withDrops e _ _ _ => exprText ctx e
  | .temp _ e => exprText ctx e
  | .funRef f => baseName f
  -- `p.f(x)` is a method call, so the call of the value `p.f` has parentheses,
  -- unless type arguments, as in `p.f[T](x)`, already tell the two apart.
  | .callValue _ (.place (.field p f)) args =>
    let called := exprText 14 (.place (.field p f))
    (if f.endsWith "]" then called else "(" ++ called ++ ")") ++ "(" ++ argsText args ++ ")"
  | .callValue _ c args => exprText 14 c ++ "(" ++ argsText args ++ ")"

/-- The text of the comparisons `es` of a chain after the first
(`chainCall`), each without its left operand. -/
def linksText : List Expr → String
  | .binary op _ b :: es => " " ++ binOpText op ++ " " ++ exprText (operandPrecs op).2 b ++ linksText es
  | .call f [_, b] :: es => (if f == inCall then " in " else " is ") ++ exprText (operandPrecs .eq).2 b ++ linksText es
  | _ => ""

/-- The text of the element of the comprehension whose clauses are `e`, or of
the key and the value, and that of its clauses. -/
def compText : Expr → String × String
  | .call "$each" [e] | .call "$member" [e] => (exprText 0 e, "")
  | .call "$pair" [k, v] => (exprText 0 k ++ ": " ++ exprText 0 v, "")
  | .call "$when" [c, e] =>
    let (element, clauses) := compText e
    (element, " if " ++ exprText 1 c ++ clauses)
  | .call f [x, source, e] =>
    let (element, clauses) := compText e
    let binding := ((loopBinding? f).map (·.keyword)).getD ""
    (element, " for " ++ binding ++ exprText 0 x ++ " in " ++ exprText 1 source ++ clauses)
  | _ => ("", "")

/-- The texts of expressions separated by commas, each at any precedence. -/
def argsText : List Expr → String
  | [] => ""
  | [e] => exprText 0 e
  | e :: es => exprText 0 e ++ ", " ++ argsText es

/-- The text of each expression, at any precedence. -/
def argTexts : List Expr → List String
  | [] => []
  | e :: es => exprText 0 e :: argTexts es
end

/-- The text of an expression that stands on a line of its own. The
printer keeps parentheses around a leading `-` or `not`, around a string
literal that would otherwise be a docstring, and around a `...` that would be
a `pass`. -/
def exprStmtText (e : Expr) : String :=
  let s := exprText 0 e
  parenIf (s == "..." || s.startsWith "-" || s.startsWith "not " || e matches .str _) s

end MojoGrimoire.Print
