import MojoGrimoire.Parse.PointerInfer
import MojoGrimoire.Parse.Dispatch

/-!
What a `for` loop does before each round and to find its next element.

A loop over a list or an array visits the elements in order. Over a place it
borrows the container, and each element is a reference into it; over a value
or a transfer it owns the container, and each element moves out of it. A
loop over a range takes the next integer from a cursor of its own.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- A borrowed iterator shares the list's origin. A consuming iterator
instead owns its remaining elements. -/
def borrowedIterator : Ty → Bool
  | .listIter _ k => !(k matches .consuming | .pointer .. | .held ..)
  | _ => false

/-- A borrowed iterator's copies and transfers keep the same origin.
A loop uses a fresh cursor even when its source is marked as a transfer.
An explicit transfer to a variable instead ends the old binding. -/
def iteratorOrigin (loop : Bool) : Expr → Expr
  | .copy p | .place p => .method p "__iter__" []
  | .transfer p => .method p (if loop then "__iter__" else "$moveIterator") []
  | e => e

/-- What a loop with the binding `b` walks over the view `source` of the type `t`, with its type:
a plain name only reads the elements, so the loop walks a view that only reads. A view that no place
holds is not given to a call for that (`$walked`). -/
def viewWalked (b : LoopBinding) (source : Expr) (t : Ty) : Expr × Ty :=
  match b, t with
  | .plain, .listIter u (.view _) =>
    if isTextSpan t then (iteratorOrigin true source, t) else
    (match source with
      | .copy p | .transfer p | .place p => readingView (.place p)
      | e => .method (.deref "$refReading" e) "$walked" [], .listIter u (.view .reading))
  | _, _ => (iteratorOrigin true source, t)

/-- A traversal's private bindings and the part that runs for each
element. The source is evaluated once, outside the body scope. -/
structure ForLoop where
  setup : List Stmt
  more : Expr
  next : List Stmt
  inner : TyEnv
  outer : TyEnv

/-- The name of the variable `x` of a loop that owns its elements, where the
body never uses it. No program can write it. -/
def unusedName (x : Name) : Name := "$unused " ++ x

/-- What stands for the variable `x` of a loop that owns its elements, where
only a part of the body uses it that may not run. No program can write it. -/
def lateName (x : Name) : Name := "$late " ++ x

/-- The loop `l` whose variable `x` has the name `y` instead. -/
def ForLoop.renamed (l : ForLoop) (x y : Name) : ForLoop :=
  let new (z : Name) := if z == x then y else z
  { l with
    next := l.next.map fun
      | .decl z t e => .decl (new z) t e
      | .assign (.var z) e => .assign (.var (new z)) e
      | s => s
    inner := { l.inner with
      vars := l.inner.vars.map fun (z, t) => (new z, t)
      fixed := l.inner.fixed.map new
      counters := l.inner.counters.map new
      loopViews := l.inner.loopViews.map new
      origins := l.inner.origins.map fun (z, o) => (new z, o) } }

/-- The name of the variable that holds an element on its way to the name that
a loop gives it. Loops inside one another each have their own. -/
def TyEnv.elementName (env : TyEnv) : Name := "$element" ++ toString env.vars.length

/-- The statements that give the element `e` of the type `t` to the name `x`
of a loop, as `b` says, by way of the variable `h` where one is needed. One
that nothing uses (`unusedName`) is made first, and then moved into its
variable, where it dies. -/
def ownElement (h : Name) (b : LoopBinding) (x : Name) (t : Ty) (e : Expr) : List Stmt :=
  if x.startsWith (unusedName "") || x == "_" then
    .decl h t (some e) :: b.bind x t (.transfer (.var h))
  else b.bind x t e

/-- A borrowed traversal shares the list with its origin. Snapshot the
length, then locate the element on every visit. An owned traversal
instead removes the first element, leaving the suffix for the next
iteration or for cleanup on an early exit. Both advance before the user
body, even when it immediately continues (#1214). The binding `b` says
what the name is (#1594): a plain one may not change; `for var` binds a
variable of its own, a copy of a borrowed element, which a view is like any
other, or the owned element itself; `for ref` binds a reference to the element
of the borrowed list `list` at the cursor's position, counted from the end for
`reversed`, which may change where the list may
(`free`). A `mirrored` traversal walks what `source` shows from its end. -/
def TyEnv.listLoop (env : TyEnv) (x : Name) (elem storage : Ty) (source : Expr)
    (b : LoopBinding := .plain) (list : Option Place := none) (free : Bool := true) (mirrored : Bool := false) :
    ForLoop :=
  let suffix := toString env.vars.length
  let name := "$items" ++ suffix
  let items := Place.var name
  let outer := env.push name storage
  let own := if b == .var then outer.push x elem else outer.counter x elem
  if !borrowedIterator storage then
    let more := if storage matches .listIter .. then "$remaining" else "__bool__"
    ⟨[.decl name storage (some source)], .method items more [],
      ownElement env.elementName b x elem (.method items "$takeFirst" []), own, outer⟩
  else
    let cursor := "$cursor" ++ suffix
    let start := Stmt.decl cursor (RangeType.mk .zero .int).ty
      (some (.method items "$positions" []))
    let index := Expr.call rangeNext [.place (.var cursor)]
    let fromEnd (p : Place) := Expr.binary .sub (.binary .sub (.method p "__len__" []) (.int 1)) index
    let index := if mirrored then fromEnd items else index
    let read := Expr.method items "$element" [index]
    let next := if x == "_" then Stmt.discard read
      else if b == .var && !isView elem then .decl x elem (some read)
      else match b, list with
        | .ref, some q =>
          .refDecl x (.place (.index q (if storage matches .listIter _ .backward then fromEnd q else index)))
        | _, _ => .refDecl x read
    let next := [next]
    let fixed := if b == .ref && free then outer.fixed else x :: outer.fixed
    let inner := if x == "_" then outer else if b == .var then own else
      { outer.push x elem with fixed, localRefs := x :: outer.localRefs }
    ⟨[.refDecl name source, start], .call rangeMore [.place (.var cursor)], next, inner, outer⟩

/-- Whether `e` cuts a text into values, which hold no reference to it. -/
def valuePieces : Expr → Bool
  | .call f _ => (stringOp f matches some (.pieces (.values _) _))
  | _ => false

/-- The loop over the range `source` of the type `t`, whose private cursor gives
the values in turn. A value of any other type has no such cursor, which the
loop then shows. -/
def TyEnv.cursorLoop (env : TyEnv) (x : Name) (source : Expr) (t : Ty) (b : LoopBinding) : ForLoop :=
  let cursor := "$cursor" ++ toString env.vars.length
  let element := ((rangeType? t).map (·.elem)).getD .unknown
  let outer := env.push cursor t
  let next := b.bind x element (.call rangeNext [.place (.var cursor)])
  let inner := if b == .plain then outer.counter x element else outer.push x element
  ⟨[.decl cursor t (some source)], .call rangeMore [.place (.var cursor)], next, inner, outer⟩

/-- A list place or a reference result borrows, while an owned result or
transfer gives up the list. An array is traversed as a list is. Other loops use a private range cursor, whose
value `for var` and `for ref` bind as a variable that may change. The
binding `b` is a list loop's (`listLoop`); the program `prog` decides
whether a borrowed list may change. The codepoints and the bytes of a text
are values, which a plain name holds as it does a number of a range (#1820). A
list whose elements lack `Deinitable` keeps them while it is traversed (#2051). -/
def TyEnv.containerLoop (env : TyEnv) (prog : Program) (x : Name) (source : Expr) (t : Ty)
    (byRef : Bool) (b : LoopBinding := .plain) : ForLoop :=
  -- The views that a literal gives name what they show, as those of a list do (#1820).
  let (source, t) := if byRef || source matches .place _ || !(t matches .array (.listIter (.struct "$text") (.view _)) _) then (source, t)
    else let (e, u) := env.heldElement prog (source, some t); (e, u.getD t)
  match t, source with
  | .list u, .place p =>
    env.listLoop x u (.listIter u .forward) (.method p "__iter__" []) b p (env.freePlace prog p)
  | .list u, _ =>
    if byRef then
      let root := "$list" ++ toString env.vars.length
      let value := b == .plain && valuePieces source
      let loop := env.listLoop x u (.listIter u .forward) (.method (.var root) "__iter__" [])
        (if value then .var else b) (Place.var root) (env.mutableAt prog source)
      { loop with setup := .refDecl root source :: loop.setup
                  inner := if value then loop.outer.counter x u else loop.inner }
    else if b == .var && lacksBound prog u "Deinitable" then
      let root := "$list" ++ toString env.vars.length
      let loop := env.listLoop x u (.listIter u .forward) (.method (.var root) "__iter__" []) b (Place.var root)
      { loop with setup := .decl root t (some source) :: loop.setup }
    else env.listLoop x u t source b
  | .array u _, .place p =>
    env.listLoop x u (.listIter u .forward) (.method p "$iterate" []) b p (env.freePlace prog p)
  | .array u _, _ =>
    let root := "$array" ++ toString env.vars.length
    if byRef then
      let loop := env.listLoop x u (.listIter u .forward) (.method (.var root) "$iterate" []) b
        (Place.var root) (env.mutableAt prog source)
      { loop with setup := .refDecl root source :: loop.setup }
    else
      let loop := env.listLoop x u (.listIter u .consuming) (.method (.transferred (.var root)) "$intoIter" []) b
      -- The iterator takes the array as a `var` parameter does: a literal is made first.
      let made := "$literal" ++ toString env.vars.length
      let taken := if source matches .list .. then
          [.decl made t (some source), .decl root t (some (.transfer (.var made)))]
        else [.decl root t (some source)]
      { loop with setup := taken ++ loop.setup }
  | .listIter u (.view _), _ =>
    let (walked, t) := viewWalked b source t
    env.listLoop x u t walked b
      (some (.var ("$items" ++ toString env.vars.length))) (env.mutableAt prog source)
  | .listIter _ (.pointer ..), _ => env.cursorLoop x source t b
  | .listIter u _, _ =>
    let list := match source with
      | .method p m [] => if ["__reversed__", "$reverse"].contains m then some p else none
      | _ => none
    env.listLoop x u t (if borrowedIterator t then iteratorOrigin true source else source) b list
      (list.any (env.freePlace prog))
  | _, _ => env.cursorLoop x source t b

/-- Whether the statement `s` binds the place that a loop assigns to (`placeName`), or
an index of it. -/
def bindsPlace : Stmt → Bool
  | .refDecl x _ | .decl x _ _ => x.startsWith placeName
  | _ => false

/-- The loop `loop` with the body `body`. A body that first finds the place that each
element is assigned to (#1819) does so before the iterator is asked for an element,
and so once more than there are elements, when the iterator gives values. One that
gives references to them is asked first. One without a test leaves by itself. `kept` finds the places of a target that is a
pattern (`keptTargets`). -/
def ForLoop.run (loop : ForLoop) (body : List Stmt) (kept : List Stmt := []) : Stmt :=
  let (before, rest) := if kept.isEmpty then body.span (!bindsPlace ·) else ([], body)
  let (found, rest) := if kept.isEmpty then rest.span bindsPlace else (kept, rest)
  if found.isEmpty || (loop.next.getLast? matches some (.refDecl ..)) then
    .whileLoop loop.more (loop.next ++ kept ++ body) else
  .whileLoop (.bool true)
    (before ++ found ++ (if loop.more matches .bool true then [] else [.ifElse loop.more [] [.loopExit .breakLoop]]) ++
      loop.next ++ rest)

/-- The loop `loop`, whose variables know the places that its references are
bound to (`TyEnv.locate`, #1822), next to those that the loop itself says of its
own variables. -/
def ForLoop.located (prog : Program) (loop : ForLoop) : ForLoop :=
  -- The list that no place of the program holds has a hidden name, of which only the loop knows the type.
  let named (env : TyEnv) : Stmt → TyEnv
    | .refDecl x e => if (env.lookup x).isSome then env else ((exprAt prog env.located e).map (env.push x ·.ty)).getD env
    | _ => env
  let origins := (loop.setup.foldl (fun env s => (named env s).locate prog s) loop.outer).origins
  let outer := { loop.outer with origins }
  let own := loop.inner.origins.take (loop.inner.origins.length - loop.outer.origins.length)
  { loop with outer, inner := loop.next.foldl (TyEnv.locate prog) { loop.inner with origins := own ++ outer.origins } }

end MojoGrimoire.Parse
