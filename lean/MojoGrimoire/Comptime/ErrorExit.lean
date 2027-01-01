import MojoGrimoire.Comptime.TraitDefaults

/-!
The `__exit__` of a `with` that takes the errors of its body, when it has
parameters in brackets (#1821).

Which `__exit__` takes an error is known before the type of the error is
(`MojoGrimoire.Parse.errorExit?`). One with parameters in brackets then gets them
from the error, whose type is that of the error in an `except` for all errors of
the body: `Error` when nothing in it raises. So the call `M.__exit__(e)` is read
as if it stood in such a handler, after the body, and is kept beside the
manager for inference (`tests/sweep/with/README.md`).

In a function that takes the manager as a value of a type parameter, the
bounds say which `__exit__` there is, whatever else its struct has.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The scope inside a statement whose block `around` puts there. -/
def Scope.inside (sc : Scope) (around : List Stmt → Stmt) : Scope :=
  { sc with wrap := fun rest => sc.wrap [around rest], around := sc.names.length }

/-- What a `with` calls for an error of its body: nothing but the plain
`__exit__`, the method of an index with parameters in brackets, or one that
inference finds. -/
inductive ErrorExit where
  | none
  | open (index : Nat)
  | found

/-- The `__exit__` for errors of a manager whose type is the struct `sd`, as the
program `source` writes it. -/
def errorExitOf (source : Program) (sd : StructDecl) : ErrorExit :=
  let signatureOf (k : Nat) := signature? source (methodKey sd k)
  match openExit? source sd signatureOf with
  | some k => .open k
  | none =>
    if sd.methods.zipIdx.any fun (fd, k) => fd.name == "__exit__" && (signatureOf k).isNone &&
        takesError source (sd.name ++ "." ++ overloadName fd.name ((sd.methods.take k).countP (·.name == fd.name))) fd
    then .found else .none

/-- Whether the traits of the type parameter with the declaration `sd` ask for an
`__exit__` that takes an error. -/
def boundTakesError (source : Program) (sd : StructDecl) : Bool :=
  (conformedTraits source sd).any fun tr => !(errorExitOf source tr matches .none)

/-- The operands that the head of the scope of the manager at the place `m` gets,
where `inner` is the scope after the statements that bind the target, and `body`
the body as read (`onErrorCall`). -/
def toldExit (r : Reader) (inner : Scope) (m : Place) (body : List Stmt) : M (List Expr) := do
  let some (.struct x) ← typeOf inner (.place m) | return []
  let x := heldStruct x
  let st ← get
  let call := s!"{st.current} {Print.placeText m}.$with"
  if st.checking then
    if let some sd := (findStruct st.out x).filter (·.archetype) then
      unless boundTakesError st.source sd do
        modify fun st => { st with viaTrait := (call, "") :: st.viaTrait }
      return []
  else if (st.viaTrait.lookup call).isSome then return [.call onErrorCall []]
  let some (s, _) := st.structs.lookup x | return []
  let some sd ← instanceDecl? x s | return []
  unless ((← sourceStruct? s).map st.source.ownMethods |>.getD sd.methods).any (·.name == "__exit__") do return []
  match errorExitOf st.source { sd with name := s } with
  | .found => return []
  | .none => return [.call onErrorCall []]
  | .open _ =>
    let e := leavingErrorName
    let caught := (inner.inside fun rest => .ifElse (.call "$try" []) body
      [.ifElse (.call exceptCall []) (.decl e .unknown (some (.call caughtCall [])) :: rest) []]).dynamics [e]
    let call ← r.expr caught (.method m "__exit__" [.place (.var e)])
    -- What the call adds to the block it stands in would name the error outside of the handler.
    modify fun st' => { st' with extra := st.extra }
    let fits := match call with
      | .method _ f _ => !isNoMatchName f
      | _ => true
    return [.call onErrorCall [← if fits then pure call else erroneous inner (.noMatchingMethod "__exit__")]]

/-- Whether the block `body` with the head `c` is a handler `except X:` for a generic
struct without its parameters, a type that no error has. -/
def isBareHandler (r : Reader) (sc : Scope) (c : Expr) (body : List Stmt) : M Bool :=
  match c, body with
  | .call "$except" _, .decl _ _ (some (.call "$caught" [])) :: _ => pure false
  | .call "$except" [.list (.struct x) []], _ => return ((← r.known sc (.var x)) matches some (.family ..))
  | _, _ => pure false

/-- The expression `e` of a `with`, as read in the scope `sc`: with the variables that the
closures in the manager refer to, which `__enter__` and `__exit__` take as any
method does (`valueArgs`). -/
def withHeld (sc : Scope) (e : Expr) : M Expr := do
  match e with
  | .call "$enter" [.place m] => pure (enterCall m (← valueArgs sc m "__enter__"))
  | .call "$within" [.place m] => match ← valueArgs sc m "__exit__" with
    | [] => pure e
    | args => pure (.call "$within" [.place m, .call onExitCall args])
  | _ => pure e

/-- The statement `s`, as read in the scope `sc`: with the `__exit__` for errors in its
head when it is the scope of a manager (`toldExit`). The name of a type is no manager,
and stays a name there. -/
def withErrorExit (r : Reader) (sc : Scope) (s : Stmt) : M Stmt := do
  if let .ifElse (.call "$within" [.call f []]) ss [] := s then
    return (typeValue? f).elim s fun x => .ifElse (.call "$within" [.place (.var x)]) ss []
  let .ifElse head@(.call "$within" (.place m :: held)) ss [] := s | return s
  let some (.ifElse (.call "$body" _) body _) := ss.getLast? | return s
  let inner := ss.dropLast.foldl Scope.after (sc.inside fun rest => .ifElse head rest [])
  pure (.ifElse (.call "$within" (.place m :: held ++ (← toldExit r inner m body))) ss [])

end MojoGrimoire.Comptime
