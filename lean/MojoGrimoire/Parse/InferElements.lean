import MojoGrimoire.Parse.InferUnpack
import MojoGrimoire.Parse.WrongTargets
import MojoGrimoire.Parse.ListPatterns
import MojoGrimoire.Parse.RunsCall

/-!
What it means to take a sequence apart, from its type (#1810).

`var [a, *b] = e`, `[a, *b] = e` and `for [a, *b] in xs` are read as a hidden
variable for the sequence, the test of its length, and one statement for each
part (`MojoGrimoire.Parse.elementsInto`). A place is held by reference, and any
other value in the hidden variable itself, which dies after the last element is
read. The test of the length raises an error when it fails, so such a statement
stands only where an error may go. Each element is what a subscript gives, in the
order of the text: a variable takes a copy, a `ref` and the name of a `for` refer
to it and may not change it, and what `*` takes is a view, or what the getter of
a struct makes of a slice.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The error that a pattern raises for a sequence of another length. -/
def lengthError : Expr := .call "Error" [.str "list pattern does not match value length"]

/-- The hidden variable for the length of the sequence `h`, which a statement asks
a struct for once when the pattern has a `*`. -/
def lengthName (h : Name) : Name := h ++ "#"

/-- The name that is in scope beside the sequence `h` where the names of a `for` without
`ref` take it apart: each may name a value that a getter gives. -/
def loopedName (h : Name) : Name := h ++ "~"

/-- What `e` names of a sequence that is taken apart (`itemPart`, `restItems`),
once the type of the sequence is known, with that of the elements where `e` is
one of them. -/
def TyEnv.sequencePart (env : TyEnv) : Expr → Option (Expr × Option Ty)
  | .place (.index (.var h) (.call "$item" [.int (.ofNat i), .int (.ofNat n), .int star])) => do
    let t ← env.lookup h
    let star := match star with
      | .ofNat k => some k
      | .negSucc _ => none
    let p := patternElement (.var h) t star n i (heldLength h t)
    pure (.place p, some t)
  | .place (.index (.var h) (.call "$rest" [.int (.ofNat before), .int (.ofNat after)])) => do
    let t ← env.lookup h
    let rest := restValue (.var h) t before after (heldLength h t)
    -- Nothing changes the elements through the view that a statement makes.
    pure (if t matches .struct _ then rest else readingView rest, none)
  | _ => none
where
  /-- The length of the sequence `h` of the type `t`. -/
  heldLength (h : Name) (t : Ty) : Expr :=
    if (env.lookup (lengthName h)).isSome then .place (.var (lengthName h)) else lengthOf (.var h) t

/-- Whether `e` is a part of a struct that is taken apart, outside of a `for` without `ref`
(`loopedName`), which the getter gives as a value. -/
def TyEnv.valuePart (env : TyEnv) (prog : Program) (e : Expr) : Bool :=
  match e, env.sequencePart e with
  | .place (.index (.var h) _), some (e', _) =>
    match env.lookup h with
    | some (.struct _) => (env.lookup (loopedName h)).isNone && !readsPlace prog env e'
    | _ => false
  | _, _ => false

/-- The statement `s` with what it takes from a sequence as an expression of its
own, or the declaration of the hidden variable for a sequence as a reference,
where its value is a place. -/
def TyEnv.takeElement (env : TyEnv) (prog : Program) (s : Stmt) : Stmt :=
  let part (e : Expr) (put : Expr → Stmt) : Stmt := ((env.sequencePart e).map fun r => put r.1).getD s
  match s with
  | .decl x t (some e) =>
    if (env.sequencePart e).isSome then part e (if x == "_" then .discard else takeWhole x t)
    else if isHeldSequence x then takeWhole x t e else s
  | .refDecl x e =>
    -- What the getter of a struct gives as a value has no place.
    if env.valuePart prog e then .expr (.call CaseFault.unreferable.callee []) else
    let u := (env.sequencePart e).bind (·.2) |>.bind (sequenceElement? prog)
    part e fun e => .refDecl x (u.elim e (fixedPlace · e))
  | .assign p e =>
    let p := latePlace p
    let e' := part e fun e => .assign p e
    -- No variable can take the view that `*` gives: its type names the sequence.
    if e matches .place (.index _ (.call "$rest" _)) && isViewOf env e then
      if env.findsNone prog p then .expr (.list (indexErrorType (.immutablePlace (.var "_"))) [targetValue p])
      else .decl (sequenceName ++ "!") .noneType (some (.place p))
    else e'
  | .discard e =>
    -- What `*_` stands for is made only where a getter makes it.
    let view : Bool := e matches .place (.index _ (.call "$rest" _)) && isViewOf env e
    if view then .discard (.int 0) else part e .discard
  | s => s
where
  /-- Whether `e` is what `*` takes from a sequence whose slices are views. -/
  isViewOf (env : TyEnv) : Expr → Bool
    | .place (.index (.var h) _) => (env.lookup h).any (· matches .list _ | .array .. | .listIter ..)
    | _ => false
  /-- The declaration of `x` with the value `e`, by reference where `x` is the
  hidden variable for a sequence and `e` a place. -/
  takeWhole (x : Name) (t : Ty) (e : Expr) : Stmt :=
    if !isHeldSequence x then .decl x t (some e) else
    -- An element of a tuple that is a value of its own moves out of it.
    if (unpackPart? e).any fun (h, _) => (env.lookup h).isNone then .decl x t (some e) else
    -- `^` moves nothing: the pattern looks at the sequence where it is.
    let e := match e with
      | .transfer p => .place p
      | e => e
    let (e', u) := inferExpr prog env .unknown e
    if (t == .unknown || some t == u) && (readsPlace prog env e && !(e' matches .call _ []) || env.refResult prog e') then .refDecl x e
    else .decl x t (some e)

/-- What reads the element that the statement `s` stores, and what stores it,
where the element comes from the getter of a struct and its place runs a call:
the getter runs first (`takeElement`). -/
def TyEnv.readElement (env : TyEnv) : Stmt → Option (Stmt × Stmt)
  | .assign p e@(.place (.index (.var h) _)) =>
    if isHeldSequence h && placeRunsCall p && (env.lookup h).any (· matches .struct _) then
      let x := h ++ "=" ++ toString env.vars.length
      some (.decl x .unknown (some e), .assign p (.transfer (.var x)))
    else none
  | _ => none

/-- What the test of the length of a sequence stands for, where `s` is one
(`lengthTest`): it raises an error, or the pattern does not fit the type at
all. Where no error may be raised, that of a `for` is told only once nothing else is
wrong in the function (`unraisedName`), and none is needed for an array that fits. -/
def TyEnv.testLength (env : TyEnv) (prog : Program) (result : Ty) (s : Stmt) : Option (List Stmt × TyEnv) :=
  match s with
  | .expr (.call "$length" (.place h :: .int n :: .bool more :: loops)) =>
    let t := (env.placeTy prog h).getD .unknown
    let env := match h, loops with
      | .var x, [.bool true] => env.push (loopedName x) .bool
      | _, _ => env
    if t == .unknown then some ([], env)
    else if (sequenceElement? prog t).isNone then some ([.expr (.call (sequenceFault prog true t).callee [])], env)
    else if more && !hasSlices t then some ([.expr (.call CaseFault.unsliced.callee [])], env)
    else
      let length := lengthOf h t
      let test := inferCond prog env (.binary (if more then .lt else .ne) length (.int n))
      let fits := match t with
        | .array _ m => if more then n ≤ m else n == m
        | _ => false
      if !loops.isEmpty && !env.errors.allowed && fits then some ([], env) else
      let checked := if !loops.isEmpty && !env.errors.allowed then
          .decl (unraisedName ++ toString env.vars.length) .bool (some (.bool true))
        else Stmt.ifElse test [(inferSimpleStmt prog result env (.expr (.call "$raise" [lengthError]))).1] []
      match more && t matches .struct _, h with
      | true, .var x => some ([checked, .decl (lengthName x) .int (some length)], env.push (lengthName x) .int)
      | _, _ => some ([checked], env)
  | _ => none

end MojoGrimoire.Parse
