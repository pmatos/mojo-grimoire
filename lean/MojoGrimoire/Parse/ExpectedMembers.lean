import MojoGrimoire.Parse.CaseValues
import MojoGrimoire.Parse.NamedCalls
import MojoGrimoire.Parse.Range
import MojoGrimoire.Parse.UntypedArguments

/-!
A member of the type that is expected, `.name` (#1819).

`.name` stands for `T.name`, where `T` is the type that is expected there: by a
variable, an assignment, a parameter, a `return` or a literal with such elements. It is a
constant of the type, a static method, a case, or a bound such as `Int.MAX`,
and any other name is the error that it is after the type's name. In `.a.b(x).c` the type is
expected of the whole, and `T.a` starts it.

An arm of a conditional takes the type that is expected of the conditional, and
otherwise that of the other arm (`TyEnv.conditional`). An operand takes the type that
the other operand's method has for it (`besideMember`). Where nothing gives a type
the name has none, `caseWithoutType`.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

mutual
/-- The value `e` of a constant as the program that runs has it: a struct with several
initializers is made by the one that takes a value for each field (`madeMark`). -/
def madeValue (prog : Program) : Expr → Expr
  | .call f args =>
    let made := if madeConstant (.call f args) then (callCandidates prog f).2.find? fun c =>
      (c.fd.params[0]?).any (·.ty == .struct madeMark) else none
    .call ((made.map (·.name)).getD f) (madeValues prog args)
  | .list t es => .list t (madeValues prog es)
  | e => e

/-- `madeValue` of each of the values `es`. -/
def madeValues (prog : Program) : List Expr → List Expr
  | [] => []
  | e :: es => madeValue prog e :: madeValues prog es
end

/-- The value of the constant `c` of the struct `t`, which the pass over
compile-time code keeps where the program has `.c`. -/
def constantOfStruct (prog : Program) (t : Ty) (c : Name) : Option (Expr × Option Ty) := do
  let .struct s := t | none
  let k ← prog.constants.find? fun k => k.owner == some s && k.name == c
  pure (madeValue prog (← k.value), some k.ty)

/-- The value of `T.c`, the member `c` of the type `t`, with its type. -/
def TyEnv.memberOfType (prog : Program) (env : TyEnv) (t : Ty) (c : Name) : Expr × Option Ty :=
  let named := Place.field (.var (Print.tyText t)) c
  let known := (caseOfEnum prog t c).or <| (memberOfDType prog t c).or <| (constantOfStruct prog t c).or <|
    (env.memberPlace prog named).map fun q => (q.read, q.ty)
  let fault := (.call (CaseFault.member (Print.tyText t) c).callee [], none)
  known.getD <| match t with
    | .struct "DType" => fault
    | .struct _ | .num _ | .bool | .string => (.place named, none)
    | _ => fault

/-- What the question with the number in `args` finds, where the type `exp` is expected
(`askedOfStart`). -/
def askedStart (exp : Ty) (args : List Expr) : Expr × Option Ty :=
  match exp with
  | .unknown => (.call CaseFault.untyped.callee [], none)
  | t => (.call memberQuestion (args ++ [.list t []]), some t)

/-- The call of a function or a type of the library with an argument, `typed` once it is inferred,
that has no type of its own: what is wrong with it (`memberArgument?`, `bracesArgument?`). `min`,
`max`, `Optional` and `List` have no type for it where no argument has one. -/
def openCall? (prog : Program) (env : TyEnv) (f : Name) (args : List Expr) (typed : Thunk (List (Expr × Option Ty))) :
    Option (Expr × Option Ty) := do
  let holds := fun a => lacksType a || f == "len" && (untypedList a).any fun es => !es.isEmpty && es.all lacksType
  guard (args.any holds && (!["min", "max", "Optional", "List"].contains f || args.all lacksType))
  guard ((env.lookup f).isNone && (findStruct prog f).isNone && !prog.funs.any (·.name == f))
  let (a, e, _) ← (args.zip typed.get).find? (holds ·.1)
  match e with
  | .call _ es => if isUntypedBraces e then pure (← bracesArgument? f es, none) else pure (← memberArgument? f a, none)
  | _ => pure (← memberArgument? f a, none)

/-- The value that `.c`, the call of `f` with `args`, stands for, if it is one
(`caseOfExpected`), where the type `exp` is expected; `.c(…)` calls the member.
`typed` are the arguments inferred with no type expected, the name `c` first, and
`infer` infers them for the parameters that they are passed to. A declaration in the
place of a value has no type either (`declaredValue?`). -/
def TyEnv.expectedMember (prog : Program) (env : TyEnv) (exp : Ty) (f : Name) (args : List Expr)
    (typed : Thunk (List (Expr × Option Ty))) (infer : List Param → List Expr) :
    Option (Expr × Option Ty) :=
  if f == askedOfStart then some (askedStart exp args) else
  if f != caseOfExpected true && f != caseOfExpected false then declaredValue? f args <|> openCall? prog env f args typed else
  some <| match exp, args with
    | .unknown, _ | _, [] => (.call CaseFault.untyped.callee [], none)
    | t, .str c :: args =>
      if f == caseOfExpected false then env.memberOfType prog t c else
      let rest (g : List Param → List Expr) (ps : List Param) := (g (⟨.read, "", .string⟩ :: ps)).tail
      if let some call := calledCase prog (.var (Print.tyText t)) (some t) c (rest infer) then call else
      match t, constantOfStruct prog t c with
      | _, some (v, u) => valueCall prog (rest infer) v u
      | .struct s, none =>
        if c == "__init__" then (.call s (rest infer (((callSig prog s).toOption.map (·.params)).getD [])), some t) else
        match findStruct prog s with
        | some sd => env.namedMethodCall prog sd s c (typed.map List.tail) args.length (rest infer) (rest infer)
        | none => (.method (.var s) c (rest infer []), none)
      | t, none => (.method (.var (Print.tyText t)) c (rest infer []), none)
    | _, _ => (.call CaseFault.untyped.callee [], none)

end MojoGrimoire.Parse
