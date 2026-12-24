import MojoGrimoire.Elab.TryEarly
import MojoGrimoire.Parse.Dispatch

/-!
Calls that never return (#1906), such as `exit(1)` and any call of a function
declared `-> Never`.

Such a call uses every variable that is in scope there and holds a whole value
on every path that leads there, so none of them dies at the call or right
before it: the program ends with those values in place
(`tests/sweep/lifetimes/README.md`). This pass writes that use out, once
inference has typed a body: a loop without an end that uses each of those
variables follows the statement of the call. The loop is never reached. It
keeps the values alive up to the call, and nothing after it can run, so a
function needs no `return` there.

A variable that some path to the call moved, in whole or in part, or left
without a value, is not used. The walk of a body finds those from its start
(`Flow`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab

/-- The places without a value on some path to a point of a body; none when no
path leads there. -/
abbrev Gone := Option (List Place)

/-- The places without a value where the paths of `a` and `b` meet. -/
def Gone.join : Gone → Gone → Gone
  | none, b => b
  | a, none => a
  | some a, some b => some (a ++ b.filter fun q => !a.contains q)

/-- What the walk of a body knows at a point of it: the places without a value
`here`, and those at the points that an error, a `break`, a `continue`, a
`return` or the failure of a case left from. -/
structure Flow where
  here : Gone
  raised : Gone := none
  broke : Gone := none
  continued : Gone := none
  returned : Gone := none
  failed : Gone := none

/-- The points where `a` or `b` leaves, and no way on. -/
def Flow.leaves (a b : Flow) : Flow :=
  { here := none, raised := a.raised.join b.raised, broke := a.broke.join b.broke,
    continued := a.continued.join b.continued, returned := a.returned.join b.returned,
    failed := a.failed.join b.failed }

/-- The variables in scope: their types, those that own their values, and
those whose parts a body may move out but must put back, which others own. In
an `elif` the hidden variables of its test are a block of their own, and do
not count. -/
structure Owners where
  env : TyEnv
  owned : List Name
  lent : List Name := []
  elif : Bool := false

mutual
/-- The places whose values evaluating `e` moves out. -/
def movedIn (prog : Program) (env : TyEnv) : Expr → List Place
  | .transfer p => p :: movedAt prog env p
  | .place p | .copy p => movedAt prog env p
  | .call _ es | .list _ es | .listInit _ es => movedInAll prog env es
  | .method p m es =>
    let owns := (((env.placeTy prog p).bind fun t => (methodSig prog t m es.length).toOption).bind (·.self)).any
      fun prm => prm.conv == .owned || prm.conv == .deinit
    let receiver := match p with
      | .transferred q => if owns then [q] else []
      | _ => []
    receiver ++ movedAt prog env p ++ movedInAll prog env es
  | .callValue _ c es => movedIn prog env c ++ movedInAll prog env es
  | .unary _ a | .temp _ a | .withDrops a .. => movedIn prog env a
  | .binary _ a b => movedIn prog env a ++ movedIn prog env b
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => []

/-- The places whose values the expressions `es` move out. -/
def movedInAll (prog : Program) (env : TyEnv) : List Expr → List Place
  | [] => []
  | e :: es => movedIn prog env e ++ movedInAll prog env es

/-- The places whose values reaching the place `p` moves out. -/
def movedAt (prog : Program) (env : TyEnv) : Place → List Place
  | .var _ => []
  | .field p _ | .transferred p => movedAt prog env p
  | .index p i => movedAt prog env p ++ movedIn prog env i
  | .deref _ e => movedIn prog env e
end

mutual
/-- Whether evaluating `e` reaches a call that never returns, whatever its
values are. -/
def neverIn (prog : Program) (env : TyEnv) : Expr → Bool
  | .call f es => (callSig prog f).toOption.any (·.result == .struct neverName) || neverInAny prog env es
  | .method p m es =>
    ((env.placeTy prog p).bind fun t => (methodSig prog t m es.length).toOption).any (·.result == .struct neverName) ||
      neverAt prog env p || neverInAny prog env es
  | .callValue t c es => (t matches .fn _ (.struct "Never[]") _) || neverIn prog env c || neverInAny prog env es
  | .list _ es | .listInit _ es => neverInAny prog env es
  | .unary _ a | .temp _ a | .withDrops a .. => neverIn prog env a
  | .binary op a b => neverIn prog env a || (op != .and && op != .or && neverIn prog env b)
  | .place p | .transfer p | .copy p => neverAt prog env p
  | .int _ | .num _ | .bool _ | .str _ | .funRef _ => false

/-- Whether evaluating `es` in order reaches such a call. -/
def neverInAny (prog : Program) (env : TyEnv) : List Expr → Bool
  | [] => false
  | e :: es => neverIn prog env e || neverInAny prog env es

/-- Whether reaching the place `p` reaches such a call. -/
def neverAt (prog : Program) (env : TyEnv) : Place → Bool
  | .var _ => false
  | .field p _ | .transferred p => neverAt prog env p
  | .index p i => neverAt prog env p || neverIn prog env i
  | .deref _ e => neverIn prog env e
end

/-- The name of the variable that a block after those of `o` declares as `x`. -/
def Owners.named (o : Owners) (x : Name) : Name :=
  if x == "_" then "$unused" ++ toString o.env.vars.length else x

/-- The place that the statement `s` lends to `exit`, which reads its argument
by reference. -/
def lentToExit : Stmt → List Place
  | .expr (.call f [.place p]) => if (libraryFunction? f).any (·.1 == "exit") then [p] else []
  | _ => []

/-- What follows the statement `s`, a call that never returns, where the places
`gone` have no value: the loop without an end that uses each variable of `o`
that holds a whole value, one that others own among them. One with a part moved
out would die there, which a value with a missing part cannot
(`partiallyDestroyed`). The `self` of an initializer, which is `built` part by
part, is not such a value: its parts stay only when the call reads one of them
(`lentToExit`). Nor is a hidden variable, whose parts are taken one by one
when a tuple is unpacked. -/
def useForever (o : Owners) (built : Bool) (gone : List Place) (s : Stmt) : List Stmt :=
  let kept := (o.owned ++ o.lent).filter fun x => !gone.any (rootOf · == x)
  let broken := (o.owned ++ o.lent).filter fun x =>
    !(built && x == "self") && !x.startsWith "$" && gone.any (rootOf · == x) && !gone.contains (.var x)
  let lent := (lentToExit s).filter fun p => built && rootOf p == "self" && !kept.contains "self"
  let used := kept.map Place.var ++ lent
  broken.map (fun x => .expr (.call endsBroken [.str x])) ++
    [.whileLoop (.bool true) (.decl foreverName .bool (some (.bool true)) :: used.map fun p => .discard (.place p))]

/-- `gone` once the place `p` has a value. -/
def filledPlace (p : Place) (gone : List Place) : List Place :=
  gone.filter fun q => q != p && !belowPlace p q

/-- The simple statement `s` where the places `gone` have no value, followed by
the use of the variables of `o` when it never ends (`useForever`), and what the
walk knows after it. A `return` of a call that never returns is that call. -/
def simpleNever (prog : Program) (built : Bool) (o : Owners) (gone : List Place) (s : Stmt) : List Stmt × Flow :=
  let moving (es : List Place) := es ++ gone.filter fun q => !es.contains q
  let after (moved : List Place) (never : Bool) (value : List Place → List Place) : List Stmt × Flow :=
    let gone := moving moved
    let raised : Gone := if stmtRaises prog s then some gone else none
    if never then (s :: useForever o built gone s, { here := none, raised }) else ([s], { here := some (value gone), raised })
  match s with
  | .decl x _ (some e) => after (movedIn prog o.env e) (neverIn prog o.env e) (filledPlace (.var x))
  | .decl x _ none => after [] false fun gone => .var x :: filledPlace (.var x) gone
  | .refDecl _ e | .discard e => after (movedIn prog o.env e) (neverIn prog o.env e) id
  | .expr (.call "$raise" es) => ([s], { here := none, raised := some (moving (movedInAll prog o.env es)) })
  | .expr e => after (movedIn prog o.env e) (neverIn prog o.env e) id
  | .print es => after (movedInAll prog o.env es) (neverInAny prog o.env es) id
  | .assign p e => after (movedAt prog o.env p ++ movedIn prog o.env e) (neverIn prog o.env e) (filledPlace p)
  | .ret value =>
    let moved := moving ((value.map (movedIn prog o.env)).getD [])
    ([s], { here := none, raised := if stmtRaises prog s then some moved else none, returned := some moved })
  | .loopExit .breakLoop => ([s], { here := none, broke := some gone })
  | .loopExit .continueLoop => ([s], { here := none, continued := some gone })
  | .loopExit .nextCase => ([s], { here := none, failed := some gone })
  | s => ([s], { here := some gone })

mutual
/-- The statement `s` of a function whose result has the type `result`, with
the uses that its calls that never return make, and what the walk knows after
it. -/
def neverStmt (prog : Program) (built : Bool) (result : Ty) (o : Owners) (gone : Gone) : Stmt → List Stmt × Flow
  | .ifElse c a b =>
    let head := gone.map fun g => movedIn prog o.env c ++ g
    if c == .call "$try" [] then
      let (a, fa) := neverBlock prog built result o gone a
      let (b, fb) := neverBlock prog built result o fa.raised b
      ([.ifElse c a b], { Flow.leaves { fa with raised := none } fb with here := fa.here.join fb.here })
    else if c == .call "$success" [] then
      let (a, fa) := neverBlock prog built result o gone a
      let (b, fb) := neverBlock prog built result o fa.here b
      ([.ifElse c a b], { Flow.leaves fa fb with here := fb.here })
    else if c == casesHead then
      let (a, fa) := neverBlock prog built result o gone a
      let (b, fb) := neverBlock prog built result o fa.failed b
      ([.ifElse c a b], { Flow.leaves { fa with failed := none } fb with here := fa.here.join fb.here })
    else if c == .call "$finally" [] then
      let (a, fa) := neverBlock prog built result o gone a
      let ways := [fa.raised, fa.broke, fa.continued, fa.returned, fa.failed].foldl Gone.join fa.here
      let (b, fb) := neverBlock prog built result o ways b
      let on (g : Gone) : Gone := g.bind fun g => fb.here.map fun h => (Gone.join (some g) (some h)).getD []
      ([.ifElse c a b], { here := on fa.here, raised := (on fa.raised).join fb.raised, broke := (on fa.broke).join fb.broke,
                          continued := (on fa.continued).join fb.continued, returned := (on fa.returned).join fb.returned,
                          failed := (on fa.failed).join fb.failed })
    else
      let taken (yes : Bool) : Gone := if canTake c yes then head else none
      let (a, fa) := neverBlock prog built result { o with elif := false } (taken true) a
      let (b, fb) := neverBlock prog built result { o with elif := isElif c b } (taken false) b
      let raised : Gone := if exprRaises prog c || conditionRaises prog then head else none
      ([.ifElse c a b], { Flow.leaves fa fb with here := fa.here.join fb.here, raised := (fa.raised.join fb.raised).join raised })
  | .whileLoop c body =>
    let test (g : Gone) : Gone := g.map fun g => movedIn prog o.env c ++ g
    let enter (g : Gone) : Gone := if canTake c true then test g else none
    let (_, first) := neverBlock prog built result o (enter gone) body
    let again := (gone.join first.here).join first.continued
    let (body, f) := neverBlock prog built result o (enter again) body
    let raised : Gone := if exprRaises prog c || conditionRaises prog then test again else none
    let done : Gone := if canTake c false then test again else none
    ([.whileLoop c body], { here := done.join f.broke, raised := f.raised.join raised, returned := f.returned, failed := f.failed })
  | s =>
    let s := match s with
      | .ret (some e) => if result == .struct neverName && neverIn prog o.env e then .expr e else s
      | .decl x t e => .decl (o.named x) t e
      | s => s
    match gone with
    | none => ([s], { here := none })
    | some gone => simpleNever prog built o gone s

/-- The statements of a block, each as `neverStmt` gives it, in the scope that
those before it leave. The variables of the block end with it. One named `_`
gets a name of its own, since it stays like the others. -/
def neverBlock (prog : Program) (built : Bool) (result : Ty) (o : Owners) (gone : Gone) : List Stmt → List Stmt × Flow
  | [] => ([], { here := gone })
  | s :: rest =>
    let (here, f) := neverStmt prog built result o gone s
    let o := match s with
      | .decl x t _ => let x := o.named x
        { o with env := o.env.push x t, owned := if o.elif && x.startsWith "$" then o.owned else x :: o.owned }
      | _ => o
    let (rest, g) := neverBlock prog built result o f.here rest
    (here ++ rest, { Flow.leaves f g with here := g.here })
end

/-- The function `fd` with the uses that its calls that never return make
(`neverStmt`). An `out` parameter has no value yet: in an initializer, whose fields are
`fields`, `self` has none until each of them has one. -/
def neverFun (prog : Program) (fd : FunDecl) (fields : Option (List Name) := none) : FunDecl :=
  let owned := (fd.params.filter fun prm => prm.conv == .owned || prm.conv == .deinit || prm.conv == .out).map (·.name)
  let o : Owners := { env := { vars := fd.params.map fun prm => (prm.name, prm.ty), resolved := [] }, owned,
                       lent := (fd.params.filter (·.conv == .mutable)).map (·.name) }
  let gone := match fields with
    | some fs => fs.map fun f => Place.field (.var "self") f
    | none => (fd.params.filter (·.conv == .out)).map fun prm => .var prm.name
  { fd with body := (neverBlock prog fields.isSome fd.result o (some gone) fd.body).1 }

/-- The program `prog`, whose bodies inference has typed, with the uses that
calls that never return make, if it has the type of such a call. -/
def withNever (prog : Program) : Program :=
  if !prog.structs.any (·.name == neverName) then prog else
  { prog with
    funs := prog.funs.map (neverFun prog)
    structs := prog.structs.map fun sd =>
      { sd with
        init := sd.init.map (neverFun prog · (some (sd.fields.map (·.1))))
        methods := sd.methods.map fun fd =>
          neverFun prog fd (if initName fd.name then some (sd.fields.map (·.1)) else none)
        deinit := sd.deinit.map fun b =>
          (neverFun prog { name := "", params := [⟨.deinit, "self", .struct sd.name⟩], result := .noneType, body := b }).body } }

end MojoGrimoire.Parse
