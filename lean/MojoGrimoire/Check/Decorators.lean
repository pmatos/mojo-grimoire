import MojoGrimoire.Core.Extension
import MojoGrimoire.Check.Errors
import MojoGrimoire.Check.PreludeNames
import MojoGrimoire.Check.Binding
import MojoGrimoire.Check.SignatureForm

/-!
The errors of decorators (#1819, `tests/sweep/small-forms/README.md`).

A decorator that the language knows is checked with the signature of its
function, or with the declaration of its struct or trait, the last one written
first. An unknown one is an error of its own, which comes later: where the body
of the function would be checked.
-/

namespace MojoGrimoire.Check

open MojoGrimoire.Core

/-- What a decorator stands on. A `caseType` is an `enum` or a `union`, a `constant`
one that a `comptime` declares. -/
inductive Decorated where
  | function
  | method
  | struct
  | caseType
  | trait
  | constant
  deriving DecidableEq

/-- The number of the arguments of a decorator, 0 without parentheses. -/
def argCount (d : Decorator) : Nat := (d.args.getD []).length

/-- Checks the arguments of `@deprecated`: a reason, a string, or `use=f`,
the declaration to use in its place. `declares` says whether a name is a
declaration. -/
def checkDeprecated (declares : Name → Bool) (d : Decorator) : Except CheckError Unit :=
  match d.args with
  | some [.text _] | some [.keyText "reason" _] => pure ()
  | some [.keyName "use" f] =>
    if declares f then pure () else throw (.invalidDecorator d.name)
  | _ => throw (.invalidDecorator d.name)

/-- Whether `s` is the number of a version, such as `1.0`, `1.2.3` or `2.0rc1`. -/
def versionText (s : String) : Bool :=
  let digits (x : String) := !x.isEmpty && x.all Char.isDigit
  match (s.splitOn ".").reverse with
  | [] => false
  | last :: rest =>
    rest.all digits && (digits last || ["rc", "a", "b"].any fun k =>
      match last.splitOn k with
      | [x, y] => digits x && digits y
      | _ => false)

/-- Checks the arguments of `@stable`: none without parentheses, or the version
since when. Only an import can have `recursive=True`. -/
def checkStable (d : Decorator) : Except CheckError Unit :=
  match d.args with
  | none => pure ()
  | some [.keyText "since" v] => if versionText v then pure () else throw (.invalidDecorator d.name)
  | _ => throw (.invalidDecorator d.name)

/-- The decorators that say who may use a declaration, of which it may have one. -/
def useDecorators : List Name := ["deprecated", "stable", "unavailable"]

/-- Checks a decorator of `useDecorators` on what `on` says: only functions and methods
are `@unavailable`. -/
def checkUse (on : Decorated) (declares : Name → Bool) (d : Decorator) : Except CheckError Unit :=
  if d.name == "stable" then checkStable d
  else if d.name == "unavailable" && !(on matches .function | .method) then throw (.invalidDecorator d.name)
  else checkDeprecated declares d

/-- Checks one decorator that gives an inline level, given the level `level`
that those after it gave: its arguments, and that it gives the same. -/
def checkLevel (level : Option InlineLevel) (d : Decorator) : Except CheckError (Option InlineLevel) := do
  let some new := d.level? | match d.args with
    | some [.level x] => throw (.unknownAttribute "InlineLevel" x)
    | some [.other (x :: _)] => throw (if d.name == "inline" then .unknownVariable x else .invalidDecorator d.name)
    | _ => throw (.invalidDecorator d.name)
  if level.any (· != new) then throw (.invalidDecorator d.name)
  pure (some new)

/-- Checks one decorator of a function or a method that the language knows,
given the inline level of those after it. -/
def checkFunctionDecorator (method generic : Bool) (declares : Name → Bool) (level : Option InlineLevel)
    (d : Decorator) : Except CheckError (Option InlineLevel) := do
  match d.name with
  | "always_inline" | "no_inline" | "inline" => return ← checkLevel level d
  | "deprecated" | "stable" | "unavailable" => checkUse (if method then .method else .function) declares d
  | "doc_hidden" => if argCount d > 0 then throw (.arityMismatch d.name 0 (argCount d))
  | "export" =>
    if generic then throw (.invalidDecorator d.name)
    unless d.args matches none | some [] | some [.text _] do throw (.invalidDecorator d.name)
  | "staticmethod" =>
    if !method then throw (.invalidDecorator d.name)
    if d.args.isSome then throw (.invalidDecorator d.name)
  | "implicit" | "parameter" => throw (.invalidDecorator d.name)
  | _ => pure ()
  return level

/-- Checks one decorator of a struct that the language knows. The alignment of
`@align` is a power of two up to 2 to the power of 29. One that is not computed from
integers alone, such as `f()`, is only checked for unknown names. -/
def checkStructDecorator (declares : Name → Bool) (d : Decorator) : Except CheckError Unit := do
  match d.name, d.args with
  | "deprecated", _ | "stable", _ | "unavailable", _ => checkUse .struct declares d
  | "doc_hidden", _ => if argCount d > 0 then throw (.arityMismatch d.name 0 (argCount d))
  | "fieldwise_init", _ => throw (.duplicate "__init__")
  | "register_passable", _ => throw (.invalidDecorator d.name)
  | "align", some [.number n] =>
    unless n > 0 && n.toNat.log2 ≤ 29 && 2 ^ n.toNat.log2 == n.toNat do throw (.invalidDecorator d.name)
  | "align", some [.text _] => throw (.missingMethod .string "__mlir_index__")
  | "align", some [.other ["True"]] | "align", some [.other ["False"]] => throw (.missingMethod .bool "__mlir_index__")
  | "align", some [.other xs] => if let some x := xs.find? (!declares ·) then throw (.unknownVariable x)
  | "align", _ => throw (.invalidDecorator d.name)
  | _, _ => pure ()

/-- Checks the decorators `ds`, in the order written, that the language knows
on what `on` says, the last first. A trait and a constant take only those of
`useDecorators`, and a trait `@explicit_destroy` too, which is checked with the list of
traits (`checkExplicitDestroy`, #2051). An `enum` or a `union` takes no `@fieldwise_init`
(#1810). Then no two
of `useDecorators` may stand together, and the body must fit
(`unfitBody` stands for one that does not) when the function is `@unavailable`. -/
def checkDecorators (on : Decorated) (generic : Bool) (declares : Name → Bool) (ds : List Decorator) :
    Except CheckError Unit := do
  match on with
  | .function | .method =>
    let _ ← ds.reverse.foldlM (checkFunctionDecorator (on == .method) generic declares) none
  | .struct => ds.reverse.forM (checkStructDecorator declares)
  | .caseType => ds.reverse.forM fun d =>
    if d.name == "fieldwise_init" then throw (.invalidDecorator d.name) else checkStructDecorator declares d
  | .trait | .constant => ds.reverse.forM fun d =>
    if on == .trait && d.name == "explicit_destroy" then pure ()
    else if useDecorators.contains d.name then checkUse on declares d else throw (.invalidDecorator d.name)
  let uses := (ds.map (·.name)).filter useDecorators.contains
  if let k :: _ := uses.filter (uses.head? != some ·) then throw (.invalidDecorator k)
  if uses.contains "unavailable" && ds.contains unfitBody then throw (.invalidDecorator "unavailable")

/-- The decorators that the language knows on what `on` says. -/
def knownDecorators : Decorated → List Name
  | .function | .method => useDecorators ++ ["always_inline", "no_inline", "inline", "doc_hidden", "export",
      "staticmethod", "implicit", "parameter"]
  | .struct | .caseType =>
    useDecorators ++ ["doc_hidden", "fieldwise_init", "align", "register_passable", "explicit_destroy"]
  | .trait => useDecorators ++ ["explicit_destroy"]
  | .constant => useDecorators

/-- The name that an argument of a call is given by, if any. -/
def _root_.MojoGrimoire.Core.DecoratorArg.key? : DecoratorArg → Option Name
  | .keyText k _ | .keyBool k _ | .keyName k _ | .keyOther k => some k
  | _ => none

/-- The error of the decorator `d`, which the language does not know: that of the
expression, a name that nothing declares, a member that a declaration lacks or
arguments that `misfits` finds do not bind, and otherwise that it is no decorator. -/
def unknownDecorator (declares : Name → Bool) (misfits : Decorator → Option CheckError) (d : Decorator) : CheckError :=
  let (names, member) := match d.name, d.args with
    | "$expression", some (.other xs :: more) | "$called", some (.other xs :: more) => (xs, more.head?)
    | x, _ => ([x], none)
  match names.find? (!declares ·), member with
  | some x, _ => .unknownVariable x
  | none, some (.level a) => .unknownAttribute (names.headD "") a
  | none, some (.text _) => .missingMethod .string "__call__"
  | none, _ => (misfits d).getD (.invalidDecorator d.name)

/-- Rejects the last of the decorators `ds` that the language does not know on
what `on` says (`unknownDecorator`). -/
def checkUnknownDecorators (on : Decorated) (declares : Name → Bool) (misfits : Decorator → Option CheckError)
    (ds : List Decorator) : Except CheckError Unit :=
  match ds.reverse.find? fun d =>
    !(knownDecorators on).contains d.name && d != unfitBody && ![extensionDecorator, extendsDecorator, seesDecorator].contains d.name with
  | none => pure ()
  | some d => throw (unknownDecorator declares misfits d)

/-- The error of the argument `a` of a decorator for a parameter of the type `t`, when a
literal is of another. -/
def misfitArg (t : Ty) : DecoratorArg → Option CheckError
  | .text _ | .keyText .. => if t matches .num _ | .bool then some (.typeMismatch t .string) else none
  | .number _ => if t == .string then some (.typeMismatch t .int) else none
  | _ => none

/-- The error of the call that the decorator `d` is, when it names the one function
of its name in `prog` and its arguments do not bind or a literal among them does not fit,
or a struct made from its fields, of which it gives another number. -/
def misfitDecorator (prog : Program) (d : Decorator) : Option CheckError := do
  let args ← d.args
  if let some sd := prog.structs.find? (·.name == d.name) then
    return ← if sd.fieldwiseInit && args.length != sd.fields.length then some (.noMatchingInit (.struct sd.name)) else none
  let [fd] := prog.funs.filter (baseName ·.name == d.name) | none
  let ps := formals ((prog.markers.lookup fd.name).getD {}) ((prog.defaults.lookup fd.name).getD []) fd.params
  match bindArgs ps (args.map (·.key?)) with
  | .error why => some why.error
  | .ok filled => (fd.params.zip filled).findSome? fun (p, i) => (i.bind (args[·]?)).bind (misfitArg p.ty)

/-- The name `x`, reversed, without the brackets that `depth` of its `]` have
opened. -/
def dropBrackets : Nat → List Char → List Char
  | d, ']' :: x => dropBrackets (d + 1) x
  | 1, '[' :: x => x
  | d + 1, '[' :: x => dropBrackets d x
  | 0, x => x
  | d, _ :: x => dropBrackets d x
  | _, [] => []

/-- The decorators of the declaration that the program keeps under `key`: a
struct's name, a function's or `S.m`. An instance of a generic function has
those of its function. -/
def decoratorsOf (prog : Program) (key : Name) : List Decorator :=
  if prog.decorators.isEmpty then [] else
  match prog.decorators.lookup key with
  | some ds => ds
  | none =>
    if key.endsWith "]" then
      (prog.decorators.lookup (String.ofList (dropBrackets 0 key.toList.reverse).reverse)).getD []
    else []

/-- Whether `x` names something: a declaration of the program or of the
prelude. In a program of several files a declaration has the mark of these
after its name, and the number of its file. -/
def declaresName (prog : Program) (x : Name) : Bool :=
  let named (n : Name) : Bool := n == x || !prog.mark.isEmpty && n.startsWith (x ++ prog.mark)
  prog.structs.any (named ·.name) || prog.funs.any (named <| baseName ·.name) ||
    preludeTraits.contains x || preludeNonTraits.contains x

/-- Checks the decorators of the declaration under `key` that the language
knows on what `on` says (`checkDecorators`). -/
def decoratorErrors (prog : Program) (on : Decorated) (key : Name) : Except CheckError Unit :=
  match decoratorsOf prog key with
  | [] => pure ()
  | ds => checkDecorators on (prog.generics.any (·.1 == key)) (declaresName prog) ds

/-- Rejects the method `m` that the struct `s` declares again with the same signature, once its decorators
fit (`decoratorErrors`, #1595). -/
def repeatedMethod {α : Type} (prog : Program) (s m : Name) : Except Rejection α := do
  (decoratorErrors prog .method (overloadName (s ++ "." ++ m) 1)).mapError (⟨s, ·⟩)
  throw ⟨s, .duplicate m⟩

/-- Checks that the language knows the decorators of the declaration under
`key` (`checkUnknownDecorators`). -/
def unknownDecorators (prog : Program) (on : Decorated) (key : Name) : Except CheckError Unit :=
  match decoratorsOf prog key with
  | [] => pure ()
  | ds => checkUnknownDecorators on (declaresName prog) (misfitDecorator prog) ds

/-- Checks the decorators of the declaration under `key`, those that the
language knows (`decoratorErrors`) and then the others
(`unknownDecorators`). -/
def allDecorators (prog : Program) (on : Decorated) (key : Name) : Except CheckError Unit :=
  decoratorErrors prog on key *> unknownDecorators prog on key

/-- Checks the decorators of the constants of a program. -/
def constantDecorators (prog : Program) : Except CheckError Unit :=
  prog.decorators.forM fun (key, ds) =>
    if key.startsWith constantKeyStart then checkDecorators .constant false (declaresName prog) ds else pure ()

/-- The decorators of the body at the place `w`. The last of the initializers of a
struct is at `S.__init__` and the ones before it at `S.__init__$1` and on, while each
has its decorators under its number in the order written. -/
def bodyDecorators (prog : Program) (w : Name) : List Decorator :=
  if prog.decorators.isEmpty then [] else
  let base := baseName w
  match base.splitOn "." with
  | [s, "__init__"] =>
    let last := ((prog.structs.find? (·.name == s)).map (·.earlierInits.length)).getD 0
    decoratorsOf prog (overloadName base ((overloadIndex w).elim last (· - 1)))
  | _ => decoratorsOf prog w

/-- Whether the body at the place `w` is that of an `@unavailable` function, which
nothing may use. -/
def isUnavailable (prog : Program) (w : Name) : Bool :=
  (bodyDecorators prog w).any (·.name == "unavailable")

end MojoGrimoire.Check
