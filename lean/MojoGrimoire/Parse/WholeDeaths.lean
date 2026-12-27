import MojoGrimoire.Check.Env
import MojoGrimoire.Core.Comprehension
import MojoGrimoire.Parse.VariableUses

/-!
A struct that dies whole before one of its parts is given a value (#1592).

A struct dies whole, after the last use of any of its parts, and a value stored into a part is such a use:
after `q.a = T(5)` the rest of `q` lives on, to die with the new part. That is not so where the new part is
moved out again and nothing else of the struct is used after the store: what would be left could not die on its own.
So nothing needs the old struct once the last statement before the store that uses it has run, and it
dies whole there, before the store. The rule, with its programs, is in `tests/sweep/destruction/README.md`.

This pass writes that death into the body, as `_ = q^`.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The call that stands for the death of a struct, its argument, that holds only parts of its value. The struct
cannot die so, which is an error where the call is reached (#1141). -/
def partlyCall : Name := "$partly"

/-- The names of the fields that lead from a variable to a part of its value. -/
abbrev Fields := List Name

/-- The variable and the names of the fields that lead to the place `p`, if nothing else does. -/
def fieldPath? : Place → Option (Name × Fields)
  | .var x => some (x, [])
  | .field p f => (fieldPath? p).map fun (x, fs) => (x, fs ++ [f])
  | _ => none

mutual
/-- The parts of the variable `x` that finding the place `p` uses, each with whether it is moved out, as `p` is if `moved` holds. -/
def placeTouches (x : Name) (moved : Bool) : Place → List (Fields × Bool)
  | .var y => if y == x then [([], moved)] else []
  | .field p f => match fieldPath? p with
    | some (y, fs) => if y == x then [(fs ++ [f], moved)] else []
    | none => placeTouches x false p
  | .index p i => placeTouches x false p ++ exprTouches x i
  | .transferred p => placeTouches x true p
  | .deref _ e => exprTouches x e

/-- The parts of the variable `x` that the expression `e` uses, each with whether it is moved out. -/
def exprTouches (x : Name) : Expr → List (Fields × Bool)
  | .int _ | .num _ | .bool _ | .str _ => []
  | .funRef f => if f == x then [([], false)] else []
  | .place p | .copy p => placeTouches x false p
  | .transfer p => placeTouches x true p
  | .call f es => (if f == x then [([], false)] else []) ++ listTouches x es
  | .list _ es | .listInit _ es => listTouches x es
  | .method p _ es => placeTouches x false p ++ listTouches x es
  | .callValue _ c es => exprTouches x c ++ listTouches x es
  | .unary _ a | .temp _ a | .withDrops a .. => exprTouches x a
  | .binary _ a b => exprTouches x a ++ exprTouches x b

/-- `exprTouches` for each of the expressions. -/
def listTouches (x : Name) : List Expr → List (Fields × Bool)
  | [] => []
  | e :: es => exprTouches x e ++ listTouches x es
end

/-- A part of a variable that is needed, but for the parts of it that are given values before. -/
structure Need where
  part : Fields
  but : List Fields := []
  deriving BEq

/-- Whether the need `n` is one of something in the part `fs`, or that holds it. -/
def Need.meets (n : Need) (fs : Fields) : Bool :=
  fs.isPrefixOf n.part || n.part.isPrefixOf fs && !n.but.any (·.isPrefixOf fs)

/-- A variable whose value this pass looks at. One that dies field by field is `apart`. Where the statements looked at
are `inLoop`, the body of a loop, one round of each loop in it is enough: more would take time that grows with a power of
the depth of the loops. -/
structure Holder where
  name : Name
  apart : Bool := false
  inLoop : Bool := false

/-- What a use of the part `fs` needs: the whole value, or the whole field of one that dies field by field. -/
def Holder.whole (h : Holder) (fs : Fields) : Need := ⟨if h.apart then fs.take 1 else [], []⟩

/-- The needs `ns` with those of `ms` that are not among them. -/
def joinNeeds (ns ms : List Need) : List Need := ns ++ ms.filter (!ns.contains ·)

/-- What is needed before the uses `ts`, where `after` is needed after them. -/
def Holder.beforeUses (h : Holder) (ts : List (Fields × Bool)) (after : List Need) : List Need :=
  ts.foldl (init := after) fun ns (fs, moved) => joinNeeds ns [if moved then ⟨fs, []⟩ else h.whole fs]

/-- What is needed before a value is stored into the part `fs`. One that nothing needs dies with what holds it. -/
def Holder.beforeStore (h : Holder) (fs : Fields) (after : List Need) : List Need :=
  let rest := after.filter (!fs.isPrefixOf ·.part)
  if after.any (·.meets fs) then
    rest.map fun n => if n.part.isPrefixOf fs then { n with but := fs :: n.but.filter (!fs.isPrefixOf ·) } else n
  else if fs.isEmpty || rest.any (·.part.isPrefixOf fs) then rest else joinNeeds rest [h.whole fs]

/-- Whether the condition `c` stands for one of the statements that are written as an `if` and are none. -/
def isMarker : Expr → Bool
  | .call f _ => f.startsWith "$" && f != "$if"
  | _ => false

mutual
/-- What is needed before the statement `s`, where `after` is needed after it, `out` where a `break`
leads, and `again` where a `continue` does. -/
def Holder.before (h : Holder) (out again : List Need) : Stmt → List Need → List Need
  | .decl x _ e, after => if x == h.name then [] else (e.map fun e => h.beforeUses (exprTouches h.name e) after).getD after
  | .refDecl _ e, after | .expr e, after | .discard e, after => h.beforeUses (exprTouches h.name e) after
  | .assign p e, after =>
    let kept := match fieldPath? p with
      | some (x, fs) => if x == h.name then h.beforeStore fs after else after
      | none => h.beforeUses (placeTouches h.name false p) after
    h.beforeUses (exprTouches h.name e) kept
  | .print es, after => h.beforeUses (listTouches h.name es) after
  | .ret e, _ => (e.map fun e => h.beforeUses (exprTouches h.name e) []).getD []
  | .loopExit .breakLoop, _ => out
  | .loopExit _, _ => again
  | s@(.ifElse c a b), after =>
    if isMarker c then if Stmt.names h.name s then joinNeeds after [⟨[], []⟩] else after else
    h.beforeUses (exprTouches h.name c) (joinNeeds (h.beforeBlock out again a after) (h.beforeBlock out again b after))
  | s@(.whileLoop c body), after =>
    if !Stmt.names h.name s then after else
    let head (again : List Need) := h.beforeUses (exprTouches h.name c)
      (joinNeeds after ({ h with inLoop := true }.beforeBlock after again body again))
    if h.inLoop then head after else head (head (head after))
  | .pass, after | .drop _, after | .dropIfPresent _, after => after

/-- What is needed before the statements of a block (`Holder.before`). -/
def Holder.beforeBlock (h : Holder) (out again : List Need) : List Stmt → List Need → List Need
  | [], after => after
  | s :: rest, after => h.before out again s (h.beforeBlock out again rest after)
end

/-- What a struct holds where a body has come to: its value but for the parts `gone`, which were moved out, or the parts
stored since it had none. It is `broken` where the ways that lead there differ. -/
inductive Holding where
  | lacks (gone : List Fields)
  | parts (stored : List Fields)
  | broken
  deriving BEq

/-- What the struct at `path` holds after the uses `ts`. -/
def Holding.afterUses (path : Fields) (ts : List (Fields × Bool)) (held : Holding) : Holding :=
  ts.foldl (init := held) fun held (fs, moved) =>
    if !moved then held else if fs.isPrefixOf path then .parts [] else if !path.isPrefixOf fs then held else
    match held with
    | .parts stored => if stored.any fun s => s != fs && s.isPrefixOf fs then .broken else .parts (stored.filter (!fs.isPrefixOf ·))
    | .lacks gone => .lacks (fs :: gone.filter (!fs.isPrefixOf ·))
    | .broken => .broken

mutual
/-- What the struct at `path` in the variable `h` holds after the statement `s`, where it held `held` before. -/
def Holder.heldAfter (h : Holder) (path : Fields) (held : Holding) : Stmt → Holding
  | .decl x _ e => if x == h.name then if e.isSome then .lacks [] else .parts [] else
      (e.map fun e => held.afterUses path (exprTouches h.name e)).getD held
  | .assign p e =>
    let held := held.afterUses path (exprTouches h.name e)
    match fieldPath? p, held with
    | some (x, fs), held =>
      if x != h.name then held else if fs.isPrefixOf path then .lacks [] else if !path.isPrefixOf fs then held else
      match held with
      | .parts stored => .parts (fs :: stored.filter (· != fs))
      | .lacks gone => if gone.any fun g => g != fs && g.isPrefixOf fs then .broken else .lacks (gone.filter (!fs.isPrefixOf ·))
      | .broken => .broken
    | none, held => held
  | .refDecl _ e | .expr e | .discard e | .ret (some e) => held.afterUses path (exprTouches h.name e)
  | .print es => held.afterUses path (listTouches h.name es)
  | .ifElse c a b =>
    let held := held.afterUses path (exprTouches h.name c)
    let (x, y) := (h.heldBlock path held a, h.heldBlock path held b)
    if x == y then x else .broken
  | .whileLoop c body =>
    let held := held.afterUses path (exprTouches h.name c)
    if h.heldBlock path held body == held then held else .broken
  | _ => held

/-- `Holder.heldAfter` for the statements of a block. -/
def Holder.heldBlock (h : Holder) (path : Fields) (held : Holding) : List Stmt → Holding
  | [] => held
  | s :: rest => h.heldBlock path (h.heldAfter path held s) rest
end

/-- Whether the first of the statements that uses the variable does more than to give the struct at `path` a whole value. -/
def Holder.storedNext (h : Holder) (path : Fields) (rest : List Stmt) : Bool :=
  match rest.find? (Stmt.names h.name) with
  | some (.assign p _) => !((fieldPath? p).any fun (x, fs) => x == h.name && fs.isPrefixOf path)
  | some (.decl x ..) => x != h.name
  | some _ => true
  | none => false

/-- The death of the struct at `path`, if it holds something. One that was stored in parts since it had no value cannot die
(`partlyCall`). -/
def Holder.death (h : Holder) (path : Fields) (held : Holding) : List Stmt :=
  let p := path.foldl .field (.var h.name)
  match held with
  | .lacks [] => [.discard (.transfer p)]
  | .parts (_ :: _) => [.discard (.call partlyCall [.place p])]
  | _ => []

mutual
/-- The statement `s` with the deaths of the struct at `path` in its blocks, where `after` is needed after it
and the struct holds `held` before it. -/
def Holder.endIn (h : Holder) (path : Fields) (held : Holding) (out again after : List Need) : Stmt → Stmt
  | s@(.ifElse c a b) =>
    if isMarker c || !Stmt.names h.name s then s else
    let held := held.afterUses path (exprTouches h.name c)
    -- Where one way starts with the death, so does the other.
    let dies (b : List Stmt) := h.storedNext path b && !(h.beforeBlock out again b after).any (·.meets path)
    let next := dies a || dies b
    .ifElse c (h.endBlock path held next out again after a) (h.endBlock path held next out again after b)
  | s@(.whileLoop c body) =>
    if !Stmt.names h.name s then s else
    let head := h.before out again s after
    .whileLoop c (h.endBlock path .broken false after head head body)
  | s => s

/-- The statements of a block with the deaths of the struct at `path`, each after the last statement that uses it, where one
that stores a part of it comes next, or before all of them, where `start` holds. -/
def Holder.endBlock (h : Holder) (path : Fields) (held : Holding) (start : Bool) (out again after : List Need) : List Stmt → List Stmt
  | [] => if start && !after.any (·.meets path) then h.death path held else []
  | s :: rest =>
    let ends := start && !(h.beforeBlock out again (s :: rest) after).any (·.meets path)
    let died := if ends then h.death path held else []
    let held := if died.isEmpty then held else .parts []
    died ++ h.endIn path held out again (h.beforeBlock out again rest after) s ::
      h.endBlock path (h.heldAfter path held s) (Stmt.names h.name s && h.storedNext path rest) out again after rest
end

/-- The paths to the structs in the variable `h` of the type `t` that hold the parts `stored`, the outer ones first. -/
def Holder.wholes (h : Holder) (prog : Program) (t : Ty) (stored : List Fields) : List Fields :=
  let paths := (stored.flatMap fun fs => (List.range fs.length).map fs.take).eraseDups
  let paths := paths.filter fun fs => !(h.apart && fs.isEmpty) && match fs.foldlM (fun t f => (fieldOf prog t f).toOption) t with
    | some (.struct s) => (findStruct prog s).any fun sd => sd.deinit.isNone && sd.fields.length > 1
    | _ => false
  paths.mergeSort (·.length ≤ ·.length)

mutual
/-- The fields that the statement `s` stores into, with their variables, and the variables that it declares. -/
def storesIn : Stmt → List (Name × Fields) × List (Name × Ty)
  | .assign p _ => (((fieldPath? p).filter (!·.2.isEmpty)).toList, [])
  | .decl x t _ => ([], [(x, t)])
  | .ifElse _ a b => let ((p, x), (q, y)) := (storesInBlock a, storesInBlock b); (p ++ q, x ++ y)
  | .whileLoop _ a => storesInBlock a
  | _ => ([], [])

/-- `storesIn` for the statements of a block. -/
def storesInBlock : List Stmt → List (Name × Fields) × List (Name × Ty)
  | [] => ([], [])
  | s :: rest => let ((p, x), (q, y)) := (storesIn s, storesInBlock rest); (p ++ q, x ++ y)
end

mutual
/-- Whether the statement `s` makes a reference to the variable `x`, which may be used where `x` is not named. -/
def refersTo (x : Name) : Stmt → Bool
  | .refDecl _ e => Expr.names x e
  | .decl _ t (some e) => t matches .listIter .. && Expr.names x e
  | .ifElse _ a b => refersToIn x a || refersToIn x b
  | .whileLoop _ a => refersToIn x a
  | _ => false

/-- `refersTo` for the statements of a block. -/
def refersToIn (x : Name) : List Stmt → Bool
  | [] => false
  | s :: rest => refersTo x s || refersToIn x rest
end

/-- The body `body` of a function with the parameters `params`, where each struct that dies whole before
a store into a part of it does so in a statement of its own. -/
def withWholeDeaths (prog : Program) (params : List Param) (body : List Stmt) : List Stmt :=
  let (stored, declared) := storesInBlock body
  if stored.isEmpty then body else
  let owned : List (Holder × Ty × Holding) := params.filterMap fun p => match p.conv with
    | .owned => some ({ name := p.name }, p.ty, .lacks [])
    | .deinit => some ({ name := p.name, apart := true }, p.ty, .lacks [])
    | _ => none
  let once := declared.filter fun (x, _) => declared.countP (·.1 == x) == 1 && stored.any (·.1 == x)
  let holders := owned ++ once.map fun (x, t) => (({ name := x }, t, .parts []) : Holder × Ty × Holding)
  holders.foldl (init := body) fun body (h, t, held) =>
    let parts := (stored.filter (·.1 == h.name)).map (·.2)
    if parts.isEmpty || refersToIn h.name body then body else
    (h.wholes prog t parts).foldl (init := body) fun body path => h.endBlock path held (held == .lacks [] && h.storedNext path body) [] [] [] body

end MojoGrimoire.Parse
