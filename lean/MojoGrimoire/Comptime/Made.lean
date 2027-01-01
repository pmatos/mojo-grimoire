import MojoGrimoire.Comptime.Names
import MojoGrimoire.Parse.Keywords
import MojoGrimoire.Core.Conditional
import MojoGrimoire.Parse.ConversionOrder

/-!
When a call makes the constants among its arguments.

The other arguments are evaluated first, from left to right, and the
constants are made just before the call, with the default values, in the order
of the parameters. So the temporaries that hold them
die first after it: `f(N, g(5))` runs `g`, then `f`, then destroys `N`, then
the result of `g` (`tests/sweep/comptime/README.md`). The call then gives its
arguments in that order, with their turns (`turnedCallee`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- An argument of a call, and whether it makes a constant. -/
abbrev MadeArg := Expr × Bool

/-- Whether evaluating the argument `e` may do something that the order of
the arguments shows. -/
def mayAct : Expr → Bool
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ | .place (.var _) | .place (.field (.var _) _) | .transfer _ => false
  | _ => true

/-- Whether a constant among the arguments `args` stands before something that its place shows. A conversion makes a
value of any argument when the program `p` declares one, and a default value is a constant too. -/
def constantsPrecede (p : Program) (args : List MadeArg) : Bool :=
  let after := args.dropWhile fun (_, made) => !made
  after.any fun (e, made) => !made && (hasConversions p || mayAct (splitKeyword e).2) || p.defaults.any (·.2.any (madeConstant ·.2))

/-- Whether the order of the arguments `args` may change when the constants
among them are made last. Two constants with names may stand in another order than the parameters. -/
def movesConstants (p : Program) (args : List MadeArg) : Bool :=
  constantsPrecede p args || args.countP (fun (e, made) => made && (splitKeyword e).1.isSome) > 1

/-- The call of the declaration `c` with the arguments `args`, its constants
last, or none when they do not fill its parameters. -/
def constantsLast (c : Callee) (args : List MadeArg) : Option Expr := do
  let (names, values) := (args.map fun (e, _) => splitKeyword e).unzip
  let c := c.spread names
  let filled ← (bindArgs (c.params.map (·.2)) names).toOption
  let params := (c.packFirst filled).zipIdx
  let all := params.filterMap fun (((_, p), i), j) => match i with
    | some i => do pure (if (args[i]?).any (·.2) then args.length + j else i, j, ← values[i]?)
    | none => p.default.map (args.length + j, j, ·)
  let all := (all.mergeSort fun a b => a.1 ≤ b.1).map (·.2)
  guard (all.length == c.params.length)
  pure (.call (boundCallee (turnedCallee (all.map (·.1)) c.cand.name)) (all.map (·.2)))

/-- The declarations of the name `f` among `fds`, which the program `p` holds, may be several. They have names of
their own only where inference gives them (`renameOverloads`). -/
def withOverloads (p : Program) (fds : List FunDecl) (f : Name) : Program :=
  if fds.countP (·.name == f) > 1 then renameOverloads p else p

/-- The callee of `cs` that the operation `out` of the program `p` runs: the only one, or the one that inference
chooses. `named` gives the name of a callee in a call. -/
def chosenCallee (sc : Scope) (p : Program) (named : Callee → Name) (out : Expr) (cs : List Callee) : M (Option Callee) := do
  if cs.length < 2 then return cs.head?
  let chosen := match (← typeWhere p sc.within sc.wrap .unknown out).map (·.2) with
    | some (.call g _) => some (calleeName g)
    | some (.method _ m _) => some m
    | _ => none
  pure (chosen.bind fun g => cs.find? fun c => g == named c || g == c.cand.name)

/-- The declaration that the call `out` of `f` with the arguments `args` runs (`chosenCallee`), or the initializer
that the call names (`taggedInit`). -/
def callRuns (sc : Scope) (p : Program) (f : Name) (args : List MadeArg) (out : Expr) : M (Option Callee) := do
  let tag := (args.getLast?.bind fun (e, _) => (splitKeyword e).1).filter (·.startsWith "$o")
  let cs := match findStruct p f with
    | some sd => initCallees p sd
    | none => funCallees (withOverloads p p.funs f) f
  chosenCallee sc p (·.cand.name) out (cs.filter fun c => tag.all fun x => c.params.any (·.1.name == x))

/-- The method `m` of the struct `s` that the operation `out` runs (`chosenCallee`). A call through a trait names its
arguments as the trait does (`viaMethod`). -/
def methodRuns (sc : Scope) (p : Program) (s m : Name) (out : Expr) : M (Option Callee) := do
  let (views, m) := viaParts m
  let methods := ((findStruct p s).map (·.methods)).getD []
  let named (c : Callee) := methodCallee s c.cand.name
  let some c ← chosenCallee sc p named out (viewCallees (withOverloads p methods m) views s m) | return none
  pure (some { c with cand := { c.cand with name := named c } })

/-- The call of the method `c` with the arguments `args`, its constants last (`constantsLast`). The first one is the receiver,
which a static method does not take. -/
def methodLast (c : Callee) (args : List MadeArg) : Option Expr :=
  if !c.cand.static then constantsLast c args else
  match args with
  | (.place q, _) :: args => (constantsLast c args).map fun e => if foundFreely q then e else .call throughValueCall [.place q, e]
  | _ => none

/-- The call of the function value `f` of the type `t` with the arguments `args`, its constants and the default values that it
uses last, or none when they are last already or do not fill the parameters of `t` in the program `p`. A type that keeps a default
value by its declaration (`keptDefault`) has no call in another order. -/
def valueLast (p : Program) (t : Ty) (f : Expr) (args : List MadeArg) : Option Expr := do
  let (names, values) := (args.map fun (e, _) => splitKeyword e).unzip
  let .fn ps _ _ := t | none
  guard (ps.formals.all fun q => (q.default.bind keptDefault?).isNone)
  let formals := (valueFormals p ps).map (·.2)
  let bound ← match bindArgs formals names with
    | .ok slots => some slots
    | .error _ => if names.any (·.isSome) then none else some ((List.range args.length).map some)
  let params ← bound.zipIdx.mapM fun (i, j) => match i with
    | some i => do pure (if (args[i]?).any (·.2) then args.length + j else i, some i, j, ← values[i]?)
    | none => ((formals[j]?).bind (·.default)).map (args.length + j, none, j, ·)
  let all := (params.mergeSort fun a b => a.1 ≤ b.1).map (·.2)
  guard (all.filterMap (·.1) != List.range args.length)
  pure (turnedValueCall t f (all.map (·.2.1)) (all.map (·.2.2)))

/-- The value of the place `p`, as the receiver of a method. -/
def receiverArg : Place → Expr
  | .transferred q => .transfer q
  | p => .place p

/-- Whether the argument `e` of the source makes a constant where it stands:
it names one, or is `comptime (…)`. -/
def makesConstant (r : Reader) (sc : Scope) (e : Expr) : M Bool := do
  match (splitKeyword e).2 with
  | .place p => pure ((← r.known sc p) matches some (.value ..))
  | .call f _ => pure (f == ctValueCall)
  | _ => pure false

/-- The operation `out` that the expression `e` of the source is, with its
constants made last. -/
def madeLast (r : Reader) (sc : Scope) (e out : Expr) : M Expr := do
  if sc.static || (← get).checking then return out
  -- A clause of a comprehension binds names, which are no arguments.
  if let .call f _ := e then if (loopBinding? f).isSome then return out
  let p := (← get).out
  let flagged (src out : List Expr) : M (List MadeArg) := do
    -- A trait has given the values of some parameters (`withTraitValues`).
    if let some last := out.getLast?.filter fun _ => src.length + 1 == out.length then
      if (splitKeyword last).1.any (·.startsWith "$o") then
        return (← (src.zip out).mapM fun (s, o) => do pure (o, ← makesConstant r sc s)) ++ [(last, false)]
    if src.length != out.length then return out.map fun o => (o, madeConstant (splitKeyword o).2)
    (src.zip out).mapM fun (s, o) => do pure (o, ← makesConstant r sc s)
  let viaMethod (recv : Expr) (m : Name) (args : List MadeArg) : M (Option Expr) := do
    if !movesConstants p args then return none
    match ← typeOf sc recv with
    -- No order of the operands of a number of lanes shows, and they may still convert.
    | some (.struct s) =>
      if (findStruct p s).any isLibraryLength then return none
      match (findStruct p s).bind (·.fields.lookup m), args with
      -- A field holds the value that is called.
      | some (.struct t), (.place q, _) :: args =>
        pure ((← methodRuns sc p t "__call__" out).bind (methodLast · ((.place (.field q m), false) :: args)))
      | some t@(.fn ..), (.place q, _) :: args => pure (valueLast p t (.place (.field q m)) args)
      | _, _ => pure ((← methodRuns sc p s m out).bind (methodLast · args))
    | some t@(.fn ..) => pure (if m == "__call__" then valueLast p t recv (args.drop 1) else none)
    | _ => pure none
  let viaValue (c : Expr) (made : Bool) (src args : List Expr) : M (Option Expr) := do
    viaMethod c "__call__" ((c, made) :: (← flagged src args))
  if let .call f src := e then if sc.names.lookup f matches some .dynamic then
    match out with
    | .call g args => return (← viaValue (.place (.var g)) false src args).getD out
    | .method q m args => return (← viaMethod (.place q) m ((.place q, false) :: (← flagged src args))).getD out
    | _ => pure ()
  let other ← match e, out with
    | .call _ src, .call f args | .callValue _ _ src, .call f args =>
      let args ← flagged src args
      if !movesConstants p args then return out
      let c ← callRuns sc p f args out
      -- The name of the copy for this number of arguments changes with each initializer that is added.
      if (findStruct p f).isSome && c.any (fun c => c.params.any (·.2.kind == .variadic) && c.params.any (·.1.name.startsWith "$o")) then
        if !constantsPrecede p args then return out
        outside "a constant before other arguments of an initializer with `*xs` and parameters in brackets"
      pure (c.bind (constantsLast · args))
    | .call f src, .callValue _ c args => viaValue c (← makesConstant r sc (.place (.var f))) src args
    | .callValue _ f src, .callValue _ c args => viaValue c (← makesConstant r sc f) src args
    | .method q _ src, .method q' m args | .callValue _ (.place (.field q _)) src, .method q' m args
    | .callValue _ (.place (.index (.field q _) _)) src, .method q' m args =>
      let args ← flagged src args
      -- `S.m(x, …)` gives the receiver as an argument.
      if let .var s := q' then
        if (sc.within.params.all (·.name != s)) && (findStruct p s).isSome then
          if !movesConstants p args then return out
          return ((← methodRuns sc p s m out).bind (constantsLast · args)).getD out
      let recv := receiverArg q'
      viaMethod recv m ((recv, ← makesConstant r sc (.place q)) :: args)
    | .binary _ a b, .binary op a' b' =>
      viaMethod a' (binaryMethod op) (← flagged [a, b] [a', b'])
    | .place (.index q i), .place (.index q' i') =>
      viaMethod (.place q') "__getitem__" (← flagged [.place q, i] [.place q', i'])
    | _, _ => pure none
  pure (other.getD out)

end MojoGrimoire.Comptime
