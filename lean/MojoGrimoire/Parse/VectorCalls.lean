import MojoGrimoire.Parse.Numbers
import MojoGrimoire.Parse.Lexer
import MojoGrimoire.Parse.Dispatch
import MojoGrimoire.Core.Keywords
import MojoGrimoire.Core.Length

/-!
The expressions of a program that are operations on vectors (#1813).

An operator with a vector on one side takes two vectors of one type, and what
stands on the other side becomes one if it can (`filled?`). A construction, a
method and a function of the prelude find the operation by its name and by
the types of their arguments. A method and a function may have arguments in
brackets, `v.slice[4, offset=2]()`, which name another type of vector, an
offset, or the lanes to pick. A number has the same methods, as a vector of
one lane.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- An inferred operand, with its type. -/
abbrev Operand := Expr × Option Ty

/-- The vector type of more than one lane of the operand `r`. -/
def lanesOf (r : Operand) : Option VectorTy := r.2.bind Ty.lanes?

/-- The operand `r` read, as a vector of the type `v` if it becomes one. -/
def asVector (v : VectorTy) (r : Operand) : Expr := borrowedTransfer (given v.ty r).1

/-- The operation `op` on the operands `a` and `b`, one of them a vector. The
exponent of a power may be a number, and a power of a number by a vector is a
violated constraint. `and` and `or` give one of their operands, as for any
struct, and no vector has `@`. -/
def vectorOperator (op : BinOp) (a b : Operand) : Option Operand := do
  guard (op != .and && op != .or && op != .matMul)
  let v ← lanesOf a <|> lanesOf b
  let fn := binaryMethod op
  let read (r : Operand) := borrowedTransfer r.1
  if op == .pow then
    match a.2.bind Ty.vector?, b.2.bind Ty.vector? with
    | some u, some w =>
      if u != w && !(b.1 matches .num (.literal _)) then
        return vectorCall { fn, self := u, to := w } [read a, read b]
    | _, _ => pure ()
  pure (vectorCall { fn, self := v } [asVector v a, asVector v b])

/-- The operation `op`, a sign or `~`, on the operand `a`, a vector. -/
def vectorUnary (op : UnOp) (a : Operand) : Option Operand := do
  let v ← lanesOf a
  guard (op matches .neg | .pos | .invert)
  pure (vectorCall { fn := unaryMethod op, self := v } [borrowedTransfer a.1])

/-- A vector of the type `v`, or a number when it has one lane, made of `es`, more
values of the type of its lanes than it has: all are computed, and the first
ones count. -/
def firstLanes (v : VectorTy) (es : List Operand) : Operand :=
  let n := es.length.nextPowerOfTwo
  let wide : VectorTy := { v with length := n }
  let zeros := List.replicate (n - es.length) (given (.num v.lane) (.int 0, some .int))
  let zeros := if v.lane == .bool then List.replicate (n - es.length) (.num (.bool false), some (.num .bool)) else zeros
  let whole := vectorOfLanes wide ((es ++ zeros).map fun (e, t) => (borrowedTransfer e, t))
  vectorCall { fn := "slice", args := [0], self := wide, to := v } [whole.1]

/-- The construction of a vector of the type `v` from the inferred `args`:
of zeros, of one value in every lane, converted as the type of the lanes
converts it, of a vector of as many lanes, each converted, or of a value for
each lane, or more (`firstLanes`). A `Bool` must fill the lanes by its name. -/
def vectorOf (v : VectorTy) (args : List Operand) : Option Operand :=
  let misfit := some (.call (noMatchName (methodCallee v.name "__init__")) (args.map (borrowedTransfer ·.1)), some v.ty)
  match args with
  | [] => filled? v (.int 0, some .int)
  | [r@(e, t)] =>
    if (literalNumber? e).isSome then filled? v r
    else match t with
    | some .bool => some (vectorCall { fn := "splat", self := v } [e])
    | some t => match t.vector? with
      | some u =>
        if u.length == 1 then some (filled v u.lane (borrowedTransfer e))
        else if u.length == v.length then some (vectorCall { fn := "cast", self := u, to := v } [borrowedTransfer e])
        else misfit
      | none => misfit
    | none => misfit
  | rs => if rs.length == v.length || v.isOpen then
      some (vectorOfLanes v (rs.map fun r => let (e, t) := given (.num v.lane) r; (borrowedTransfer e, t)))
    else
      let es := rs.map (given (.num v.lane))
      if !es.all (·.2 == some (.num v.lane)) then misfit
      else some (if es.length < v.length then (.call vectorOutside (rs.map (·.1)), some v.ty) else firstLanes v es)

/-- The construction `V(fill=b)` that the callee `f` names (`fillCallee`): `b`,
a `Bool` or a boolean scalar, in every lane of a vector of booleans. -/
def vectorFilled (f : Name) (args : List Operand) : Option Operand := do
  let v ← VectorTy.ofName? (f.drop (fillCallee "").length).toString
  guard (f == fillCallee v.name)
  let [r] := args | none
  let (e, t) := given (.num .bool) r
  some (if v.lane == .bool && t == some (.num .bool) then filled v .bool (borrowedTransfer e)
    else (.call (noMatchName (methodCallee v.name "__init__")) [borrowedTransfer e], some v.ty))

/-- The conversion of a vector to the type `t` of a number, which takes one
number: an error. -/
def vectorToNumber (t : NumTy) (args : List Operand) : Option Operand := do
  let [r] := args | none
  let v ← lanesOf r
  pure (vectorCall { fn := "scalar", self := v, to := ⟨t, 1⟩ } [borrowedTransfer r.1])

/-- The construction `Scalar(x)`, which names no type of number: `x` itself, a number
or a `Bool`. A text fits several constructors, and any other argument none. -/
def scalarOf (args : List Operand) : Operand :=
  let read := args.map (borrowedTransfer <| splitKeyword ·.1 |>.2)
  match args with
  | [(e, some t)] =>
    if (t.isNum || t == .bool) && (splitKeyword e).1.isNone then (e, materialized e t)
    else (.call (if textTy (some t) then ambiguousName "SIMD.__init__" else noMatchName "SIMD.__init__") read, none)
  | _ => (.call (noMatchName "SIMD.__init__") read, none)

/-- The construction `SIMD[t](…)`, which `f` names: of a vector, each lane is
converted, as `v.cast[t]()` does. A literal of a fraction is a `Float64` first,
so an integer cuts it. Any other number is left to the conversion to `t`, but a `Bool` must fill the lanes of a vector of booleans by its name. No other
arguments fit, a number of lanes among them. -/
def vectorOfAny (f : Name) (args : List Operand) : Option Operand := do
  let t ← anyLengthOf? f
  let misfit := some (.call (noMatchName "SIMD.__init__") (args.map (borrowedTransfer <| splitKeyword ·.1 |>.2)), some (.num t))
  let [r@(e, u)] := args | misfit
  if let some v := lanesOf r then
    return vectorCall { fn := "cast", self := v, to := ⟨t, v.length⟩ } [borrowedTransfer e]
  if (splitKeyword e).1.isSome || u == some lengthTy then misfit
  else if e matches .num (.literal _) then some (.unary (.cast t) (given float64 r).1, some (.num t))
  else if t == .bool && u == some .bool then some (vectorCall { fn := "splat", self := ⟨t, 1⟩ } [e])
  else none

/-! # Arguments in brackets -/

/-- An argument in brackets of an operation on vectors: a number, which also
stands for a truth value, or the name of a member of `DType`. -/
inductive LaneArg where
  | int (n : Int)
  | dtype (t : NumTy)

/-- The argument that the tokens `ts` are. -/
def laneArg? : List Tok → Option LaneArg
  | [.int n] => some (.int n)
  | [.sym "-", .int n] => some (.int (-n))
  | [.ident "True"] => some (.int 1)
  | [.ident "False"] => some (.int 0)
  | [.ident "DType", .sym ".", .ident t] | [.sym ".", .ident t] => (NumTy.ofDType? t).map .dtype
  | _ => none

/-- The name `m` without its brackets, and the arguments in them, each after
the name of its parameter if it has one. -/
def laneArgs? (m : Name) : Option (Name × List (Option Name × LaneArg)) := do
  if !m.endsWith "]" then return (m, [])
  let base := (m.takeWhile (· != '[')).toString
  let toks ← (lex ((m.drop (base.length + 1)).dropEnd 1).toString).toOption
  let toks := (toks.map (·.tok)).filter (· != .newline)
  if toks.isEmpty then return (base, [])
  let args ← (toks.splitOn (.sym ",")).mapM fun
    | .ident x :: .sym "=" :: ts => (laneArg? ts).map (some x, ·)
    | ts => (laneArg? ts).map (none, ·)
  pure (base, args)

/-- The argument for the parameter `x`, the one at the index `i`. -/
def laneArgAt (args : List (Option Name × LaneArg)) (i : Nat) (x : Name) : Option LaneArg :=
  (args.lookup (some x)) <|> (args[i]?.bind fun (y, a) => if y.isNone then some a else none)

/-- The number for the parameter `x`, the one at the index `i`, or `n` when
none is given. -/
def laneNumber (args : List (Option Name × LaneArg)) (i : Nat) (x : Name) (n : Option Int := none) : Option Int :=
  match laneArgAt args i x with
  | some (.int k) => some k
  | some _ => none
  | none => n

/-- The number type for the parameter `x`, the one at the index `i`. -/
def laneType (args : List (Option Name × LaneArg)) (i : Nat) (x : Name) : Option NumTy :=
  match laneArgAt args i x with
  | some (.dtype t) => some t
  | _ => none

/-! # Methods and functions -/

/-- The call of the method `m` on the vector or number `self` with the
inferred arguments `rest`, when it is an operation on vectors. One whose
arguments in brackets are not written out is outside the subset, and one with
arguments missing is an error. -/
def vectorMethod (m : Name) (self : Operand) (rest : List Operand) : Option Operand := do
  let v ← self.2.bind Ty.vector?
  let base := (m.takeWhile (· != '[')).toString
  guard (isVectorMethod m)
  let es := borrowedTransfer self.1 :: rest.map (borrowedTransfer ·.1)
  let some (fn, args) := laneArgs? m | return (.call vectorOutside es, none)
  some ((call? v self rest fn args).getD (.call (misboundCallee (.missing base)) es, none))
where
  /-- The operation `fn` with the arguments `args` in brackets on `self`, a
  vector of the type `v`, if they fit. -/
  call? (v : VectorTy) (self : Operand) (rest : List Operand) (fn : Name) (args : List (Option Name × LaneArg)) :
      Option Operand := do
  let e := borrowedTransfer self.1
  let call (c : VectorCall) (es : List Expr) := vectorCall c (e :: es)
  match rest with
  | [] =>
    if reductionNames.contains fn then
      let k ← laneNumber args 0 "size_out" (some 1)
      return call { fn, self := v, to := { v with length := k.toNat } } []
    match fn with
    | "reduce_bit_count" | "is_power_of_two" | "reversed" => guard args.isEmpty; call { fn, self := v } []
    | "split" | "deinterleave" => call { fn, self := v, to := { v with length := ← made args (v.length / 2) } } []
    | "cast" => call { fn, self := v, to := ⟨← laneType args 0 "target", v.length⟩ } []
    | "to_bits" => guard args.isEmpty; call { fn, self := v, to := ⟨← (v.lane.bits?).bind unsignedOf?, v.length⟩ } []
    | "slice" =>
      let k ← laneNumber args 0 "output_width"
      call { fn, args := [← laneNumber args 1 "offset" (some 0)], self := v, to := { v with length := k.toNat } } []
    | "rotate_left" | "rotate_right" | "shift_left" | "shift_right" =>
      call { fn, args := [← laneNumber args 0 "shift"], self := v } []
    | "shuffle" => call { fn, args := ← lanePicks args, self := v } []
    | _ => none
  | [a] =>
    if (maskMethods.lookup fn).isSome then
      guard args.isEmpty
      return call { fn, self := v } [asVector v a]
    if fn == "join" || fn == "interleave" then
      return call { fn, self := v, to := { v with length := ← made args (2 * v.length) } } [asVector v a]
    match fn with
    | "insert" =>
      -- A literal has no lanes to insert.
      let w := (a.2.bind Ty.vector?).getD ⟨v.lane, 1⟩
      let part := if (literalNumber? a.1).isSome then borrowedTransfer a.1 else asVector { v with length := w.length } a
      call { fn, args := [← laneNumber args 0 "offset" (some 0)], self := v, to := { v with length := w.length } } [part]
    | "shuffle" => call { fn := "shuffle2", args := ← lanePicks args, self := v } [asVector v a]
    | _ => none
  | [a, b] =>
    guard args.isEmpty
    match fn with
    | "clamp" | "fma" => call { fn, self := v } [asVector v a, asVector v b]
    | "select" =>
      let w := (lanesOf a <|> lanesOf b <|> a.2.bind Ty.vector? <|> b.2.bind Ty.vector?).getD v
      let w := { w with length := v.length }
      call { fn, self := v, to := w } [asVector w a, asVector w b]
    | _ => none
  | _ => none
  /-- The number of lanes that a vector is made with: `n`, unless its brackets hold one
  that is not known (`MojoGrimoire.Comptime.resizedName`). -/
  made (args : List (Option Name × LaneArg)) (n : Nat) : Option Nat :=
    match args with
    | [] => some n
    | [(some "lanes", .int k)] => some k.toNat
    | _ => none
  /-- The lanes that a `shuffle` picks. -/
  lanePicks (args : List (Option Name × LaneArg)) : Option (List Int) :=
    args.mapM fun
      | (none, .int n) => some n
      | _ => none

/-- The call of the method `m`, `unsafe_load` or `unsafe_store`, on the pointer
`self` with the inferred arguments `rest`, when it moves a vector or starts at
an offset, the first argument then (#1903). The number of lanes is the first
argument in brackets, `width`; a store takes it from its value otherwise. An
`alignment` and `volatile` change no result. -/
def pointerLanes (m : Name) (self : Operand) (rest : List Operand) : Option Operand := do
  let .listIter t (.pointer ..) ← self.2 | none
  let base := (m.takeWhile (· != '[')).toString
  guard (laneMoves.contains base)
  let place (e : Expr) : Place := match e with
    | .place p => p
    | e => .deref "$refPointer" e
  let es := rest.map (borrowedTransfer ·.1)
  let misfit : Operand := (.method (place self.1) (noMatchName base) es, none)
  let .num lane := t | return misfit
  let v : VectorTy := ⟨lane, 1⟩
  let outside : Operand := (.call vectorOutside (self.1 :: es), none)
  let some (fn, args) := laneArgs? m | return outside
  let (at_, value) ← match fn, rest with
    | "unsafe_load", [] => some (none, none)
    | "unsafe_load", [k] => some (some k, none)
    | "unsafe_store", [x] => some (none, some x)
    | "unsafe_store", [k, x] => some (some k, some x)
    | _, _ => none
  let p := place (at_.elim self.1 fun k => .method (place self.1) "unsafe_offset" [intIndex .int (given .int k)])
  let named := ["width", "alignment", "volatile", "invariant", "non_temporal"]
  if args.any (fun (x, a) => x.any (!named.contains ·) || a matches .dtype _) || (args.drop 1).any (·.1.isNone) then
    return misfit
  let some w := laneNumber args 0 "width" (some ((value.bind lanesOf).elim 1 (·.length))) | return outside
  let to := { v with length := w.toNat }
  if !(to.wellFormed || to.isOpen) || (v.lane == .bool && to.length != 1) then return outside
  let name := laneMoveName fn to
  match value with
  | none => pure (.method p name [], some to.ty)
  | some x =>
    let (e, u) := given to.ty x
    if u != some to.ty then return misfit
    pure (.method p name [borrowedTransfer e], some .noneType)

/-- The call of the method `m` in `MojoGrimoire.Check.helperMethods` of the pointer
`self` with the inferred arguments `rest`. `write` takes values that end without
running anything, `$writeCopy` and `$writeMade` stand for `unsafe_write(copy=x)`
and `unsafe_write(init_with=f)`, and `unsafe_deinit_pointee_with(f)` gives the value
to `f` where it lies. -/
def pointerHelper (prog : Program) (m : Name) (self : Operand) (rest : List Operand) : Option Operand := do
  let .listIter t (.pointer ..) ← self.2 | none
  guard (helperMethods.contains m)
  let p : Place := match self.1 with
    | .place p => p
    | e => .deref "$refPointer" e
  let write (e : Expr) : Operand := (.method p "$write" [e], some .noneType)
  let unmet : Operand := (.call (unmetCallee false m) (self.1 :: rest.map (·.1)), none)
  match m, rest with
  | "write", [x] => pure <| if trivialType (trivialStructs prog.structs) t then write (given t x).1 else unmet
  | "$writeCopy", [(.place q, _)] => pure <| match copyingOf prog t with
    | .none => unmet
    | .explicit => write (.copy q)
    | .implicit => write (.place q)
  | "$writeCopy", [x] => pure (write (given t x).1)
  | "$writeMade", [(f, some u)] => pure (write (.callValue u f []))
  | "unsafe_deinit_pointee_with", [(f, some u)] => pure (.callValue u f [.method p "$take" []], some .noneType)
  | "swap_pointees", [q] | "unsafe_write_move_from", [q] =>
    pure (.call (functionName m [Print.tyText t]) [borrowedTransfer self.1, borrowedTransfer q.1], some .noneType)
  | _, _ => pure (.method p (noMatchName m) (rest.map (·.1)), none)

/-- The call of the function `f` of the prelude on the inferred arguments `rs`,
the first of them a vector, when it is an operation on vectors. The arguments
of `min` and `max` become vectors of the first one's type. -/
def vectorFunction (f : Name) (rs : List Operand) : Option Operand := do
  let v ← lanesOf (← rs.head?)
  let es := rs.map (asVector v)
  match f, rs.length with
  | "min", k | "max", k =>
    if (rs.drop 1).all (fun r => (given v.ty r).2 == some v.ty) then
      vectorCall { fn := f, args := if k == 2 then [] else [k], self := v } es
    else pure (.call (noMatchName f) es, some v.ty)
  | "divmod", 2 => vectorCall { fn := f, self := v } es
  | "len", 1 => vectorCall { fn := "__len__", self := v } es
  | "any", 1 | "all", 1 => vectorCall { fn := f, self := v } es
  | "abs", 1 | "round", 1 => vectorCall { fn := "__" ++ f ++ "__", self := v } es
  | "pow", 2 => vectorOperator .pow (← rs[0]?) (← rs[1]?)
  | _, _ => none

/-- The call of `bitcast` or `pack_bits` of `std.memory`, with its arguments
in brackets in the name `f`, on the inferred arguments `rs`. Without them,
`pack_bits` gives the unsigned integer that has a bit for each lane. An
argument that is no vector, or no vector of boolean values for `pack_bits`,
has the wrong type. -/
def bitsFunction (f : Name) (rs : List Operand) : Option Operand := do
  let (fn, args) ← laneArgs? f
  guard (fn == "bitcast" || fn == "pack_bits")
  let misbound : Operand := (.call (misboundCallee (.missing fn)) (rs.map (borrowedTransfer ·.1)), none)
  let [r] := rs | some misbound
  let v := (r.2.bind Ty.vector?).getD ⟨.int .uint8, 1⟩
  let e := if (literalNumber? r.1).isSome then (given (.num v.lane) r).1 else borrowedTransfer r.1
  let n ← laneNumber args 1 "width" (some (if fn == "bitcast" then v.length else 1))
  if fn == "bitcast" then
    if args.isEmpty then return misbound
    let t ← laneType args 0 "dtype"
    return ← vectorCall { fn, self := v, to := ⟨t, n.toNat⟩ } [e]
  let t := laneType args 0 "dtype"
  if t.isNone && !args.isEmpty then none else
  match t <|> unsignedOf? v.length with
  | some t => vectorCall { fn, self := { v with lane := .bool }, to := ⟨t, n.toNat⟩ } [e]
  | none => pure (.call vectorOutside [e], none)

/-- The operation on vectors that a call of `f` is, by its name and the
inferred arguments `args`: the construction of a vector, `V(fill=b)`, `len` or
another function of the prelude, or a function of `std.memory` that `prog`
imports. -/
@[irreducible] def vectorConversion (prog : Program) (f : Name) (args : Thunk (List Operand)) : Option Operand :=
  if let some v := (VectorTy.ofName? f).filter (·.length != 1) then vectorOf v args.get
  else if (numberCallee? prog f).isSome && args.get.length > 1 then (numberCallee? prog f).bind fun t => vectorOf ⟨t, 1⟩ args.get
  else if f.startsWith (fillCallee "") then vectorFilled f args.get
  else if prog.imported.any fun g => memoryFunctions.contains g && f.startsWith g then bitsFunction f args.get
  else if !builtinName prog f then none
  else if f == "SIMD" then some (.call (noMatchName "SIMD.__init__") (args.get.map (·.1)), none)
  else if f == "len" || libraryFunctions.contains f then vectorFunction f args.get
  else none

end MojoGrimoire.Parse
