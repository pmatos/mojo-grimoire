import MojoGrimoire.Parse.AllocationCalls
import MojoGrimoire.Parse.Overloads
import MojoGrimoire.Parse.LoopElse
import MojoGrimoire.Parse.TupleTypes
import MojoGrimoire.Core.Conditional
import MojoGrimoire.Parse.FunctionSource
import MojoGrimoire.Parse.LibraryOrigins
import MojoGrimoire.Parse.Representation
import MojoGrimoire.Parse.TupleSearch
import MojoGrimoire.Core.TypeValue
import Std.Data.HashSet

/-!
The declarations that only inference finds a program to need.

Some types of tuples are those of the program's tuple literals (#1332), and
a conditional whose arms are places of one type is a call of the function
that returns a reference to one of them (#1753). Inference finds both, so it
runs again once they are declared, until it finds no other.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The type `t` that the name of a function of the library gives, whose arguments show a text without the origin
of the view: an operand is one once it is read (`shownViews`), so the name says only that there is one. -/
def givenViews : Ty → Ty
  | .listIter (.struct "$text") (.held ..) => textSpan
  | .list t => .list (givenViews t)
  | .array t n => .array (givenViews t) n
  | t => plainViews t

/-- The function named `f` that returns a reference to one of two places, if
it is one (`pickName`): `def f(c: Bool, ref a: T, ref b: T) -> ref [a, b] T`,
which returns `a` when `c` holds, and `b` otherwise. Its parameters are `read` ones when what it returns may not change. The
function of `fixedName` returns a reference to the only place that it takes. -/
def pickDecl? (prog : Program) (f : Name) : Option FunDecl := do
  let typed (s : String) : Option Ty := if prog.structs.any (·.name == heldStruct s) then some (.struct s)
    else (appliedArguments prog (tupleName [s])).bind (·.head?.map givenViews)
  if let some s := fixedArg? f then
    return ⟨f, [⟨.ref, fixedParam, ← typed s⟩], ← typed s, [.ret (some (.place (.var fixedParam)))],
      some [fixedParam], false⟩
  let (fixed, s) ← pickArg? f
  let t ← typed s
  let conv : Conv := if fixed then .read else .ref
  let give (x : Name) : List Stmt := [.ret (some (.place (.var x)))]
  pure <| FunDecl.closedOrigins [t] ⟨f, [⟨.read, "c", .bool⟩, ⟨conv, "a", t⟩, ⟨conv, "b", t⟩], t,
    [.ifElse (.place (.var "c")) (give "a") (give "b")], some ["a", "b"], false⟩

/-- The function `g`, `repr`, `swap`, `searchFunction` or one of `originFunctions`, named `f`, for elements whose type, `inner` in the text of its name, names
origins: each is a parameter of the function, `def F[held0: Origin](this: List[Pointer[Int, held0]], ..)`, so that the
result names the origins that the arguments do. -/
def originDecl? (prog : Program) (f g : Name) (inner : String) : Option FunDecl := do
  let represents := g == "repr" || g == reprWriter
  -- The name says what the pointers in the element may do (`closedText`).
  let told := represents || g == "swap"
  guard ((told || g == searchFunction || originFunctions.contains g) && (inner.splitOn "Self.held0").length > 1)
  let us ← appliedArguments prog (tupleName [inner])
  let uses := (us.drop 1).filterMap typeNumber?
  let us := if g == searchFunction then us else us.take 1
  let ts := (us.foldl (fun (k, ts) u => (k + (originsIn u).length, ts ++ [sameUse u (closedTy (s!"held{·}") k u)]))
    (0, ([] : List Ty))).2
  let t ← ts.head?
  let t := if told && !(t matches .listIter ..) then withUses uses t else t
  -- A view of a text only reads.
  let origins := ", ".intercalate (((if told then [t] else us).flatMap originsIn).zipIdx.map fun ((kind, _), k) =>
    s!"held{k}: {if kind == .reading then "ImmOrigin" else "Origin"}")
  let (source, names) ← if represents then reprText prog t (g == "repr")
    else if let (true, [row, value]) := (g == searchFunction, ts) then
      some (tupleSearchSource value ((tupleTypes? prog row).getD []), [("Row", row), ("K", value)])
    else (·, []) <$> functionSource g [t]
  let source := source.replace "def F(" s!"def F[{origins}]({if g == "listReserved" then "like: List[T], " else ""}"
  let own ← libraryText (("F", .struct f) :: ("T", t) :: names) source
  own.funs.head?.map (FunDecl.origins own)

/-- The function of the prelude named `f`, if it is one that a text of the
library declares (`functionDecl`, #1824). -/
def functionDecl? (prog : Program) (f : Name) : Option FunDecl := do
  let (g, inner) ← libraryFunction? f
  if let some fd := originDecl? prog f g inner then return fd
  let ts ← if (rangeType? (.struct inner)).isSome then some [.struct inner]
    else (appliedArguments prog (tupleName [inner])).map (·.map givenViews)
  (FunDecl.closedOrigins ts <| FunDecl.withTuples prog ·) <$> if g == "repr" || g == reprWriter then ts.head?.bind (reprDecl prog f · (g == "repr"))
    else if allocationFunctions.contains g then ts.head?.bind (memoryDecl prog f g) else functionDecl f g ts

/-- The program `prog` with the function named `f` declared after its other
declarations, if it returns a reference to one of two places (`pickDecl?`) is
one of the prelude's (`functionDecl?`) or stands for a method (`methodValueDecl?`). `q` is what inference made of the
program, which also declares the types that stand for the type parameters of the
copies of a function with a parameter `*xs`. -/
def declarePick (q prog : Program) (f : Name) : Program :=
  if prog.funs.any (·.name == f) then prog else
  if let some x := typeValue? f then
    if (findStruct prog f).isSome then prog else
    { prog with
      structs := prog.structs ++ [typeValueDecl x]
      order := if prog.order.isEmpty then [] else
        prog.order ++ [.struct prog.structs.length (typeValueDecl x).defaultMembers] }
  else
  match pickDecl? prog f <|> functionDecl? prog f <|> functionDecl? q f <|> methodValueDecl? prog f with
  | none => prog
  | some fd => { prog with
      funs := prog.funs ++ [fd]
      order := if prog.order.isEmpty then [] else prog.order ++ [.func prog.funs.length] }

/-- The program `prog` with the functions named `names` declared, each in its
turn (`declarePick`). A name that declares nothing is not tried again before
another declares something. -/
def declarePicks (q prog : Program) (names : List Name) : Program :=
  -- A table of all names helps only where many are looked up.
  let declared := if (names.drop 32).isEmpty then ∅ else Std.HashSet.ofList (prog.funs.map (·.name))
  let start : Program × Std.HashSet Name := (prog, ∅)
  ((names.filter (!declared.contains ·)).foldl (init := start) fun (prog, tried) f =>
    if tried.contains f then (prog, tried) else
    let next := declarePick q prog f
    if next.structs.length == prog.structs.length && next.funs.length == prog.funs.length then (prog, tried.insert f)
    else (next, ∅)).1

/-- The program `prog` with the library's types and tuples `names`, which `q`, what inference
made of it, uses, declared. These may name the archetypes of the copies of functions with `*xs` or
`**k` (#1917), which only `q` has: then their overloaded methods take their internal names here,
where these archetypes are known. -/
def declareTypes (q prog : Program) (names : List Name) : Program :=
  let beside := q.structs.filter fun sd => sd.archetype && !prog.structs.any (·.name == sd.name)
  let next := names.foldl (declareTuple beside (q.structs.length + 64)) prog
  if beside.isEmpty then next else
    let n := prog.structs.length
    let named := renameOverloads { next with structs := next.structs ++ beside }
    { next with structs := next.structs.take n ++ (named.structs.drop n).take (next.structs.length - n) }

/-- The rounds of inference that find the declarations that a program needs
at most (`inferRounds`). -/
def roundLimit : Nat := 64

/-- The program `prog` with the types of tuples and the choices of places
that it uses declared, and what `infer` makes of it, with the `else` block of
each loop where the loop ends (`joinLoopElses`). Each round declares
what the one before it found, up to `fuel` of them. -/
def inferRounds (infer : Program → Program) (prog : Program) : Nat → Program × Program
  | 0 => (prog, joinLoopElses (infer prog))
  | fuel + 1 =>
    let q := infer prog
    let next := declareTypes q prog (programTuples q)
    let next := declarePicks q next (programCallNames q)
    if next.structs.length == prog.structs.length && next.funs.length == prog.funs.length then (prog, joinLoopElses q)
    else inferRounds infer next fuel

end MojoGrimoire.Parse
