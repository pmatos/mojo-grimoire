import MojoGrimoire.Parse.Orderings
import MojoGrimoire.Check.TypeArity
import MojoGrimoire.Check.PointerMethods
import MojoGrimoire.Check.PreludeAttributes
import MojoGrimoire.Core.StaticTuple
import MojoGrimoire.Parse.CallNames
import MojoGrimoire.Parse.CollectionArguments
import MojoGrimoire.Parse.EmptyViews
import MojoGrimoire.Parse.Operators
import MojoGrimoire.Parse.Orderings
import MojoGrimoire.Parse.Parser
import MojoGrimoire.Parse.RefCalls

/-!
What a postfix chain reads: a place or an expression, the place that a
further postfix form reads from it, and what brackets and dots after a name
or a member mean. `MojoGrimoire.Parse.chain` reads the chain itself.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- What a postfix chain has read so far: a place, or an expression. -/
inductive Term where
  | place (p : Place)
  | expr (e : Expr)

/-- The expression a term stands for: a place used as a value. -/
def Term.toExpr : Term → Expr
  | .place p => .place p
  | .expr e => e

/-- The place a postfix form reads from the term `t`: a place itself, or
the location that a call names, at the point of use, as is that of a literal
or of the result of an operator (#238, #2056). -/
def Term.asPlace : Term → P Place
  | .place p | .expr (.place p) => pure p
  | .expr (.transfer p) => pure (.transferred p)
  | .expr e => callPlace e

/-- The type that `type` reads, where it stands as a value or a member of it does:
no call follows it, and no parameter of it is left open. Nothing is read
otherwise. -/
def typeAlone? (type : P Ty) : P (Option Ty) := do
  match (do let t ← type; pure (t, ← atSym "(")).run (← get) with
  | .ok ((t, false), st) =>
    if (Ty.structNames t).contains "_" then return none
    set st
    return some t
  | _ => pure none

/-- The arguments `args` of the construction of a variant, whose value may be
given by its name, `value` (#2059). A name that no initializer has makes one
argument too many. -/
def variantValues (args : List Expr) : P (List Expr) := do
  let (names, values) := (args.map splitKeyword).unzip
  if names.all (·.isNone) || names == [some "value"] then return values
  if names == [some "init_with"] then return args
  pure (values ++ [.int 0])

/-- What `Variant(…)` with the arguments `args` makes: with `copy=` or `move=` the type is
that of the value. One value gives no types to choose from, which is an error of
its instantiation, and no initializer takes another number. -/
def bareVariant (args : List Expr) : Expr :=
  match args.map splitKeyword with
  | [(some x, e)] => if x == "copy" || x == "move" then .call "Variant" args else .call (noMatchName "Variant") [e]
  | [(none, _)] => .call typeMissing []
  | es => .call (noMatchName "Variant") (es.map (·.2))

/-- The arguments `args` of the construction of a static tuple (#2060), whose
one value may be given by its name, `fill`. No initializer has another name. -/
def staticValues (args : List Expr) : P (List Expr) := do
  let (names, values) := (args.map splitKeyword).unzip
  pure (if names.all (·.isNone) || names == [some "fill"] then values else [.call (noMatchName "StaticTuple") values])

/-- The generic types that `collectionValue` makes. -/
def collectionNames : List Name := ["Dict", "Deque", "LinkedList", "BinaryHeap", "BitSet", hashBuilder]

/-- The generic types of which a file may name a member: `Counter[Int].fromkeys`. -/
def memberTypes : List Name := ["Optional", "Set", "Variant", "StaticTuple", "IndexList", "Counter", maybeOwner] ++ collectionNames

/-- What the arguments `args` make of the type `t`, an application of the
generic type `g` of deques, linked lists, heaps or sets of small numbers, or
of the type of `g` that they give: a value of these elements, or one by the
keywords of `makerNames` (#2061). The list of `elements` is no literal, whose
type nothing would give. -/
def collectionValue (g : Name) (t : Option Ty) (args : List Expr) : P Expr := do
  let (names, values) := (args.map splitKeyword).unzip
  let other := Expr.call (noMatchName g) values
  let made (m : Name) := (t.map fun t => methodCallee (Print.tyText t) m).getD heldDequeCall
  if names.all (·.isNone) then
    return match t with
      | some t => if args.isEmpty || g == "Deque" || g == "LinkedList" || g == "BitSet" then .list t values else other
      | none => if args.isEmpty then other else
          if g == "Deque" then .call dequeCall values else if g == "LinkedList" then .call linkedListCall values
          else if g == "BitSet" then .call bitSetCall values else other
  let given := (names.map (·.getD "")).zip values
  -- An empty tuple says that the elements which do not fit are left out, as they are without it.
  let given := if g == "BitSet" then given.filter (· != ("truncate_set_bits", .call tupleCall [])) else given
  if let ("BitSet", some _, [("resized_from", .place p)]) := (g, t, given) then
    return .call (made "$from") [.place p]
  let sizes := sizeKeywords g
  let elements := given.lookup "elements"
  let known := given.all fun (x, _) => (g == "Deque" && x == "elements") || (sizes.lookup x).isSome
  if !known || elements.any (· matches .list ..) || t.isNone && elements.isNone then return other
  let sizes := sizes.map fun (x, e) => (given.lookup x).getD e
  pure (elements.elim (.call (made "$sized") sizes) fun e => .call (made "$holding") (e :: sizes))

/-- The declaration that brackets after the place `p` name, as `applied`
reads them (`appliedPlace`). After a member they name a method only when a
call follows: in `m.cells[i, j]` they hold indices (#1740). -/
def appliedCallee (p : Place) (applied : P (Option Place)) : P (Option Place) := do
  let st ← get
  let q ← applied
  if p matches .var _ then return q
  if ← atSym "(" then return q
  set st
  return none

/-- Keep the enclosing type of a `Self` operand separate from the
source spelling. Replacing it by a bare name would let a local hide
that type. The separator cannot occur in a source name or index, and
prevents tagging the same expression twice. -/
def indexWithSelf (owner s : Name) : Name :=
  if s.contains 'S' && indexSpelling s &&
      (lex s).toOption.any (fun ts => ts.any (·.tok == .ident "Self")) then
    s ++ "$" ++ owner
  else s

/-- Reads a name declared where a value stands, `var x` or `ref x`, which the
checker rejects, or a tuple after `var`. `target` reads what follows `word`. -/
def declaredHere (word : String) (target : P Term) : P Term := do
  let _ ← next
  match word, ← target with
  | _, e@(.place (.var _)) | "var", e@(.expr (.call "$tuple" _)) => pure (.expr (.call ("$" ++ word) [e.toExpr]))
  | _, _ => fail s!"'{word}' patterns are only valid on the left side of an assignment"

/-- Reads `()`. -/
def noArguments : P Unit := do
  expectSym "("
  expectSym ")"

/-- Reads what follows the pointer type `t` in an expression: `.unsafe_dangling()`,
or the arguments that make a pointer, which `args` reads, or nothing, where it is
the type. -/
def pointerFrom (t : Ty) (args : P (List Expr)) : P Expr := do
  if (← atSym ".") && (← peek2) == some (.ident Check.danglingName) then
    let _ ← next
    let _ ← next
    noArguments
    return Check.danglingPointer t
  if ← endsType then return typeValue t
  expectSym "("
  return .list t (← args)

/-- The arguments of a call for new memory (`MojoGrimoire.Check.newMethod`): how
many values, and the alignment, which has a name. Others leave the call with
more arguments than it takes. -/
def memoryArguments (args : List Expr) : List Expr :=
  match args.map splitKeyword with
  | [(none, n)] | [(some "count", n)] => [n]
  | [(none, n), (some "alignment", a)] | [(some "count", n), (some "alignment", a)] |
    [(some "alignment", a), (some "count", n)] => [n, a]
  | es => if es.isEmpty || es.length > 2 then es.map (·.2) else es.map (·.2) ++ [.int 1, .int 1]

/-- Reads the type in the brackets of `size_of[T]`, `align_of[T]` or
`unsafe_stack_allocation[n, T]`: `type`, or the `DType` of numbers. One that has no numbers
keeps its name. -/
def stackedType (type : P Ty) : P Ty := do
  if (← peek) == some (.ident "DType") && (← peek2) == some (.sym ".") then
    let _ ← next
    let _ ← next
    let k ← memberName
    return (NumTy.ofDType? k).elim (.struct ("DType." ++ k)) .num
  type

/-- Reads the call of a function with arguments in brackets, whose method is `m`
(`MojoGrimoire.Check.typedMethods`): `size_of[T]()`, `unsafe_alloc[T](n)`,
`unsafe_stack_allocation[n, T]()` or `unsafe_memset_zero[count=n](p)`. Here `type` reads `T`, `value` an expression
and `args` the arguments. -/
def typedQuestion (m : Name) (type : P Ty) (value : P Expr) (args : P (List Expr)) : P Expr := do
  let f ← name
  expectSym "["
  if m == Check.bracketMark then
    let x ← name
    expectSym "="
    let v ← value
    expectSym "]"
    expectSym "("
    return .call f ((← args) ++ [keywordArg (if fillingFunctions.contains f then inBrackets x else x) v])
  let ask (t : Ty) (es : List Expr) : P Expr := do
    return .method (← callPlace (Check.danglingPointer (.listIter t (.pointer .changing .untracked)))) m es
  if m == Check.stackMethod then
    let n ← value
    expectSym ","
    let t ← stackedType type
    let alignment ← if ← acceptSym "," then
        expectKw "alignment"
        expectSym "="
        pure [← value]
      else pure []
    expectSym "]"
    noArguments
    ask t (n :: alignment)
  else
    let t ← if Check.layoutMethods.any (·.2 == m) then stackedType type else type
    expectSym "]"
    if m == Check.newMethod then
      expectSym "("
      ask t (memoryArguments (← args))
    else
      noArguments
      ask t []

/-- Reads `Span[T, o](unsafe_ptr=p, length=n)`, or `Span[T, o]()` (`emptyCall?`), where `type` reads the type and
`args` the arguments, when that is what comes next. -/
def viewFrom? (type : P Ty) (args : P (List Expr)) : P (Option Expr) := do
  let .ok (t@(.listIter _ kind), rest) := type.run (← get) | return none
  if let some (e, after) := emptyCall? t rest then
    set after
    return some e
  let reads ← match kind with
    | .view access => pure (access == .reading)
    | .held k _ => pure (k == .reading)
    | _ => return none
  unless [.sym "(", .ident "unsafe_ptr"].isPrefixOf (rest.toks.map (·.tok) |>.take 2) do return none
  set rest
  let _ ← next
  let view := Expr.call "Span" (← args)
  if kind matches .held _ .any then return some (.list t [heldView view])
  if reads then return some (.method (← callPlace view) "$reading" []) else return some view

/-- Reads `Self.m(…)`, the call of a method of the struct being read, whose arguments `args` reads, when that
is what comes next and the struct has origin parameters: each stands for itself there. The name of the struct
says nothing of them, `V.m(…)`, which leaves them to the arguments. -/
def ownCall? (args : P (List Expr)) : P (Option Expr) := do
  if (← get).ownOrigins.isEmpty then return none
  let next4 : List Tok := ((← get).toks.take 4).map (·.tok)
  let [.ident "Self", .sym ".", .ident m, .sym "("] := next4 | return none
  let .struct s ← selfType (← get).ownStruct | return none
  for _ in [0:4] do discard next
  return some (.method (.var s) m (← args))

/-- Reads a call of the view or struct `x` that has its type, or an origin,
before the arguments, when that is what comes next: `Span[T](x)`, `Self(x)` in a
struct with origin parameters, `V[o](x)` of one, and `V[o].m(x)` for a static method of one. `value` reads a value,
`type` a type and `args` the arguments. -/
def originCall? (x : Name) (value : P Expr) (type : P Ty) (args : P (List Expr)) (fuel : Nat) : P (Option Expr) := do
  if let some access := viewName? x then
    if ← bracketsFollow x then
      let start : List Tok := (((← get).toks.drop 2).take 3).map (·.tok)
      let written : ViewAccess := match start with
        | [.ident "mut", .sym "=", .ident b] => if b == "True" then .changing else .reading
        | _ => access
      let t := viewApplied written (← type)
      -- The type itself, among the arguments of a declaration.
      if (← atSym "]") || (← atSym ",") then return some (typeValue t)
      expectSym "("
      return some (.call typedSpan (.list t [] :: (← args)))
  if x == "StringSpan" && (← bracketsFollow x) then
    let .ok (t, rest) := type.run (← get) | return none
    if let some (e, after) := emptyCall? t rest then
      set after
      return some e
    unless t matches .listIter _ (.held ..) do return none
    unless rest.toks.head?.any (·.tok == .sym "(") do return none
    set { rest with toks := rest.toks.drop 1 }
    return some (.call typedSpan (.list t [] :: (← args)))
  if x == "Self" && !(← get).ownOrigins.isEmpty && (← peek2) == some (.sym "(") then
    let s := (← get).ownStruct
    let _ ← next
    let _ ← next
    return some (.list (← selfType s) [.call s (← args)])
  if let some r ← ownCall? args then return some r
  let some os := (← get).heldStructs.lookup x | return none
  unless ← bracketsFollow x do return none
  let _ ← next
  let t ← heldType? x os value type fuel (call := true)
  if ← acceptSym "." then
    let m ← memberName
    expectSym "("
    -- `V[_].m(x)` leaves each origin to the arguments, as `V.m(x)` does.
    let named := match t with
      | .struct s => namedReceiver s
      | _ => x
    return some (.method (.var named) m (← args))
  expectSym "("
  return some (.list t [.call (match t with | .struct s => heldStruct s | _ => x) (← args)])

/-- Reads what follows the applied type `t` in an expression: the arguments
that make a value of it, which `values` reads, or, after an `Atomic[T]`, the
call of an operation, `.m(…)`, whose arguments `args` reads (#1906). A `Layout`
takes named arguments, and `.single()` makes one of a single place (#1822). The
arguments of an owner may have names too. Any type is made from another value
of it by the names `copy` and `move`. `value` reads an ordering in brackets. -/
def appliedCall (t : Ty) (values args : P (List Expr)) (value : P Expr) : P Expr := do
  let generic := match t with
    | .fn _ r _ => appliedGeneric? r
    | _ => none
  if generic == some layoutOwner then
    if ← acceptSym "." then
      expectKw "single"
      noArguments
      return .list t [keywordArg "length" (.int 1)]
    expectSym "("
    return .list t (← args)
  if generic == some "Atomic" && (← acceptSym ".") then
    let m ← memberName
    if ← orderingNext m then
      let ks ← orderingArguments m value
      expectSym "("
      return .list t [.call (staticMark ++ orderedForm (pointedForm m)) (ks ++ (← args))]
    expectSym "("
    return .list t [.call (staticMark ++ pointedForm m) (← args)]
  expectSym "("
  if [some (.ident "copy"), some (.ident "move")].contains (← peek) && (← peek2) == some (.sym "=") then
    return .list t (← args)
  if generic == some "Atomic" then
    let (names, given) := ((← args).map splitKeyword).unzip
    return if names.all (·.all (· == "value")) then .list t given else .call (noMatchName "Atomic") given
  return .list t (← if [allocationOwner, thinOwner, singleOwner, maybeOwner].any (generic == some ·) then args else values)

/-- The call `Index(…)` with the arguments `es`, of a list of the type `IndexList[ts]`. -/
def indexList (ts : List Ty) (es : List Expr) : Expr :=
  .list (appliedTy "IndexList" ts) (es.map fun e => if e matches .int _ then e else .call asIndexCall [e])

/-- The value that a call of the type `x` of the library makes where the
program gives it no arguments in brackets, if such a call is next: `args` reads
the arguments of a call, and `values` those that no keyword gives. -/
def openCollection? (x : Name) (args values : P (List Expr)) : P (Option Expr) := do
  if importedGenerics.contains x && !(← peek2).any [.sym "(", .sym "[", .sym "."].contains && !(← get).locals.contains x &&
      (← appliesHere x) then
    let _ ← next
    return some (.call (typeValueName (openTypeName x)) [])
  unless (← peek2) == some (.sym "(") do return none
  let read (p : P (List Expr)) : P (List Expr) := do
    let _ ← next
    expectSym "("
    p
  if x == "Index" && (← get).imports.contains x && !(← get).locals.contains x then
    let es ← read values
    return some (indexList [literalTy es.length] es)
  unless ["Variant", "StaticTuple", "IndexList", "Counter"].contains x || collectionNames.contains x do return none
  -- A program may have a `Dict` of its own, but none with this name of a parameter,
  -- which the printer gives an argument that fits no initializer.
  if x == "Dict" && (← peek3) != some (.ident "none0") then return none
  unless ← appliesHere x do return none
  if x == "Variant" then return some (← bareVariant <$> read args)
  if x == "StaticTuple" || x == "IndexList" then return some (.call (noMatchName x) ((← read args).map (splitKeyword · |>.2)))
  if x == "Counter" then
    let (names, es) := ((← read args).map splitKeyword).unzip
    return some (.call (if names.all (·.isNone) then counterCall else noMatchName x) es)
  some <$> (do collectionValue x none (← read args))

/-- Whether `p` names a type of variants. -/
def namesVariant (p : Place) : Bool :=
  match p with
  | .var x => isVariantName x
  | _ => false

/-- Whether `m` names a method of a type of the library with arguments in
brackets, as in `v.slice[4]()` or `v.isa[Int]()`, or the initializer of the type `p` of variants
with them. -/
def takesBrackets (p : Place) (m : Name) : Bool :=
  (takesLanes m || isSpreadMove m || isVariantMethod m || isStaticMethod m || ["repeat[", "test_range["].any (m.startsWith ·) || m.startsWith "__init__[" && namesVariant p) &&
    m.endsWith "]"

/-- The construction of the generic type `x` with the arguments `es` and too few types in
brackets, which fits no initializer. `Dict()` has none of them anyway. -/
def misfitCall (x : Name) (es : List Expr) : Expr :=
  .call (if x == "Dict" && es.isEmpty then x else noMatchName x) es

/-- What an expression that starts with the applied type `t` of the generic type
`x` reads as: the type, where it ends an index of a variant; the type before a
member of it; or the value that the arguments after it make. `args` and
`values`, and `value`, are as for `appliedCall`. -/
def appliedTerm (x : Name) (t : Ty) (values args : P (List Expr)) (value : P Expr) : P Term := do
  if memberTypes.contains x && (← atSym ".") then return .place (.var (Print.tyText t))
  -- Alone, it is a type: `conforms_to(Optional[Int], Copyable)`.
  unless (← atSym "(") || (← atSym ".") do return .expr (typeValue t)
  let given : P (List Expr) := do
    expectSym "("
    args
  let lacks := match t with
    | .fn ps _ _ => Check.lacksArguments x ps.types.length
    | _ => false
  if lacks && (← atSym "(") then
    let es := (← given).map (splitKeyword · |>.2)
    return .expr (misfitCall x es)
  if x == "StaticTuple" || x == "IndexList" then return .expr (.list t (← staticValues (← given)))
  let copies := [some (.ident "copy"), some (.ident "move")].contains (← peek2) && (← peek3) == some (.sym "=")
  if x == "Variant" && (t matches .fn .nil ..) then return .expr (bareVariant (← given))
  if x == "Variant" && !copies then return .expr (.list t (← variantValues (← given)))
  if collectionNames.contains x && !copies then return .expr (← collectionValue x t (← given))
  if (x == "Set" || x == "Counter") && !copies then
    let (names, es) := ((← given).map splitKeyword).unzip
    return .expr (if names.all (·.isNone) then .list t es else .call (noMatchName x) es)
  .expr <$> appliedCall t values args value

/-- Reads `.c` or `.c(…)`, a case or another member of the type that is
expected where it stands (#1810, #1813). `args` reads the arguments. -/
def memberOfExpected (args : P (List Expr)) : P Expr := do
  let some (.ident _) ← peek2 | fail "expected a name"
  let _ ← next
  let c ← memberName
  if ← acceptSym "(" then return .call (caseOfExpected true) (.str c :: (← args))
  return .call (caseOfExpected false) [.str c]

end MojoGrimoire.Parse
