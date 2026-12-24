import MojoGrimoire.Comptime.Expression

/-!
Calls of a declaration that still has open parameters: what the brackets and
the arguments of the call do not tell is an error
(`tests/sweep/open-types/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The place that a callee is without the brackets at its end, and the
arguments in each of these. -/
def calleeParts : Place → Place × List (List BracketArg)
  | .var x => let (h, lists) := splitText x; (.var h, lists)
  | .index p i => let (h, lists) := calleeParts p; (h, lists ++ [[(none, i)]])
  | .deref _ (.method p "__getitem__" []) => let (h, lists) := calleeParts p; (h, lists ++ [[]])
  | p => (p, [])

/-- The declaration with open parameters that the callee `p` names, and the
arguments in its last brackets, if it names one: a struct or a function with
parameters, or a constant that stands for one or has some of its own. -/
def openCallee (r : Reader) (sc : Scope) (p : Place) : M (Option (Meaning × List BracketArg)) := do
  let (h, lists) := calleeParts p
  let source := (← get).source
  let asOpen (m : Option Meaning) : M (Option Meaning) := do
    match ← m.mapM (force r sc) with
    | some m@(.family ..) => pure (some m)
    | some (.type _) => if lists.isEmpty then pure none else reject sc (.arityMismatch "" 0 1)
    | _ => pure none
  let head ← match h with
    | .var x => do
      let g := sc.real x
      if let some m := sc.names.lookup g then asOpen m else
      if source.structs.any (·.name == g) then
        pure (if (signature? source g).isNone then none else some (.family g [] [])) else
      let cs ← candidates g
      if !cs.isEmpty then pure (if cs.all fun (_, _, sig) => sig == {} then none else some (.family g [] [])) else
      if lists.any (opensLibrary source g ·) then pure (some (.family g [] [])) else
      if g.contains '.' then asOpen (← r.known sc h) else asOpen (← constantOf none "" [] g)
    | h => asOpen (← r.known sc h)
  let some head := head | return none
  match ← lists.dropLast.foldlM (applied r sc) head with
  | m@(.family ..) => pure (some (m, lists.getLast?.getD []))
  | _ => reject sc (.arityMismatch "" 0 1)

/-- What the arguments `args` of a call of the constant `c` tell of its
parameters, when its value is a struct: what they tell of those of the struct,
by the initializer that they fit. -/
def inferThrough (r : Reader) (sc : Scope) (c : CtConst) (start : Start) (args : List Expr) (f : Found) :
    M Found := do
  let own : Scope := { names := start.1, within := declScope (constantKey c) }
  let some (.struct s) := c.value.bind writtenType? | return f
  let some (g, sig, _, pairs) ← appliedOf r own s | return f
  let some sd ← sourceStruct? g | return f
  for init in initParams sd do
    if let .ok given := filledBy (← get).source init.1 init.2 args then
      let found ← inferFrom r sc (structScope g) given { names := sig.params.map (·.name) }
      if !found.got.isEmpty then
        return ← pairs.foldlM (init := f) fun f (q, e) => match found.got.lookup q with
          | some m => matchArg r own 100 e m f
          | none => pure f
  return f

/-- `construct`, with the variables that the call passes beside `args`
(`hiddenArgs`). -/
def constructAll (t : Ty) (args : List Expr) : M Expr := do
  let more ← match t with
    | .struct x => hiddenArgs (x ++ ".__init__")
    | _ => pure []
  pure (construct t (args ++ more))

/-- Calls the open declaration `m` with `brackets` in brackets and the
arguments `args`, which tell what stays open. A constant with parameters is
what it stands for. -/
def callFamily (r : Reader) (sc : Scope) : Nat → Meaning → List BracketArg → List Expr → M Expr
  | 0, _, _, _ => outside "constants too deeply nested"
  | n + 1, m, brackets, args => do
    let .family g given closed := m | outside "a call of what is not open"
    let start : Start := (given, closed)
    let source := (← get).source
    if source.structs.any (·.name == g) then return ← constructOpen r sc g start brackets args
    if let some ps := libraryParams? source g then
      if given.isEmpty && closed.isEmpty && brackets.isEmpty && !importedGenerics.contains g then return .call g args
      -- The first value tells the type of the lanes or of the elements, and none how many there are.
      let infer (f : Found) : M Found := do
        let some u := (← args.head?.mapM (typeOf sc)).join | return f
        if ["Optional", "Set", "StaticTuple", "Counter", "Deque", "LinkedList"].contains g then
          return (ps.head?.map (f.add ·.name (.type (settledTy u)))).getD f
        let some v := u.vector? | return f
        return f.add "dtype" (.value ((← get).dtypeOf v.lane) dtypeTy)
      let params ← bindParams r sc g { params := ps } [] brackets infer (some (.noMatchingInit (.struct g))) start
      return construct (← libraryWith g params) args
    let some c := constantAt? source g | callOpen r sc g start brackets args
    let isType := (c.value.bind writtenType?).isSome
    let params ← bindParams r sc g c.sig (namesAround c.sig start) brackets (inferThrough r sc c start args)
      (if isType then some (.noMatchingInit (.struct g)) else none) start
    match ← constantWith r sc c start params with
    | .type t => constructAll t args
    | .value (.place (.var g)) _ => do
      requestPlain r g
      pure (.call g (args ++ (← hiddenArgs g)))
    | .value e (.fn ..) => pure (.callValue .unknown e args)
    | m@(.family ..) => callFamily r sc n m [] args
    | m => use r sc g m

end MojoGrimoire.Comptime
