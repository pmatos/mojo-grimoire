import MojoGrimoire.Parse.LoopElements

/-!
Loops whose elements are tuples that hold a view (#1820).

`for i, c in enumerate(s.codepoint_slices())` takes each tuple apart at once.
No tuple here holds a view, so the loop walks the lists below `enumerate` and
`zip` side by side, and each name of the pattern gets the part made for it.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The variable that holds the element `k` of the tuple that the loop would
have in the hidden variable `h`. -/
def sharedPart (h : Name) (k : Nat) : Name := "$part " ++ h ++ "." ++ toString k

/-- The variable that a `var` pattern makes for the element `k` of a tuple
literal, which it takes apart as the hidden variable `h`, when an element is a
view. -/
def ownPart (h : Name) (k : Nat) : Name := "$own " ++ h ++ "." ++ toString k

/-- The loops over the lists below one call of `enumerate` or `zip`, put
together: the elements are parts of the hidden tuple `h`, the first of them the
part `k`. The loop ends with the shortest list. -/
def TyEnv.sideBySide (prog : Program) (h : Name) (env : TyEnv) (k : Nat) : List (Expr × Ty) → Option ForLoop
  | [] => none
  | (e, t) :: rest => do
    let e := match e with
      | .call f [a] => if f == keptArgument || f == givenArgument then a else e
      | e => e
    guard !(t matches .listIter ..)
    let elem ← iterated? prog t
    guard (isTextSpan elem || isHeldText elem || elem == .struct codepointName || elem matches .num _ | .bool | .string)
    let first := env.valueLoop prog (sharedPart h k) e t
    if rest.isEmpty then return first
    let next ← TyEnv.sideBySide prog h first.outer (k + 1) rest
    pure { setup := first.setup ++ next.setup, more := first.more
           next := first.next ++ .ifElse (.unary .not next.more) [.loopExit .breakLoop] [] :: next.next
           inner := { next.inner with
             vars := first.inner.vars.take (first.inner.vars.length - first.outer.vars.length) ++ next.inner.vars
             localRefs := first.inner.localRefs ++ next.inner.localRefs
             counters := first.inner.counters ++ next.inner.counters
             fixed := sharedPart h k :: next.inner.fixed }
           outer := next.outer }

/-- The loop over `source`, a call of `enumerate` or of `zip` that walks a list
of views at least, whose tuples the pattern of the hidden variable `x` takes
apart. -/
def TyEnv.viewTupleLoop? (env : TyEnv) (prog : Program) (x : Name) (source : Expr) : Option ForLoop := do
  guard (isUnpacked x)
  let h := (x.dropSuffix? (ownedUnpack "")).elim x (·.toString)
  let .call f args := source | none
  let lists := args.filterMap fun
    | .callValue t a [] => some (a, t)
    | _ => none
  guard (lists.any fun (_, t) => t matches .list (.listIter (.struct "$text") (.view _)) | .list (.listIter (.struct "$text") (.held ..)) || t matches .array (.listIter (.struct "$text") _) _)
  -- The names of a plain pattern stand for the views themselves.
  let named (loop : ForLoop) : ForLoop := if h != x then loop else
    { loop with inner := { loop.inner with loopViews := (List.range (lists.length + 1)).map (sharedPart h) ++ loop.inner.loopViews } }
  match ← iteratorCallee? f, args with
  | "zip", _ => (env.sideBySide prog h 0 lists).map named
  | "enumerate", [_, start] =>
    let count := "$count" ++ toString env.vars.length
    let n := sharedPart h 0
    let loop ← (env.push count .int).sideBySide prog h 1 lists
    pure <| named { loop with
      setup := .decl count .int (some start) :: loop.setup
      next := loop.next ++ [.decl n .int (some (.place (.var count))),
        .assign (.var count) (.binary .add (.place (.var count)) (.int 1))]
      inner := loop.inner.counter n .int }
  | _, _ => none

/-- What a `for` over what the library has does, as `forLoop` says, also over
tuples that hold a view. -/
def TyEnv.libraryLoop (env : TyEnv) (prog : Program) (x : Name) (source : Expr) (t : Ty)
    (b : LoopBinding := .plain) : ForLoop :=
  (env.viewTupleLoop? prog x source).getD (env.forLoop prog x source t b)

/-- What a loop's variable `part` that counts through a text holds: a view whose type names its origin is the
value itself, and any other is taken out of the list that holds it (#1820). -/
def TyEnv.countedPart (env : TyEnv) (part : Name) : Expr :=
  if (env.lookup part).any isHeldText then .place (.var part) else .method (.transferred (.var part)) "$takeFirst" []

end MojoGrimoire.Parse
