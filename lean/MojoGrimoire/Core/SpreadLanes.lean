import MojoGrimoire.Core.Vector

/-!
The methods of a pointer to a number that read or write the lanes of a vector at places that do not follow one
another in memory (#1822).

`p.unsafe_strided_load[width=4](k)` reads every `k`-th number from `p` on, and `p.unsafe_strided_store(v, k)`
writes the lanes of `v` there. `p.unsafe_gather(at)` reads the number at each of the offsets `at`, and
`p.unsafe_scatter(at, v)` writes there. Both may have a mask, whose lanes say which numbers are read or written.
-/

namespace MojoGrimoire.Core

/-- The methods, with the names of their parameters. -/
def spreadMoves : List (Name × List Name) :=
  [("unsafe_strided_load", ["stride"]), ("unsafe_strided_store", ["val", "stride"]),
    ("unsafe_gather", ["offset", "mask", "default"]), ("unsafe_scatter", ["offset", "val", "mask"])]

/-- The name `m` of a method without its arguments in brackets, and without the names of its arguments that
`spreadKeywords` adds. -/
def plainMethod (m : Name) : Name := (m.takeWhile fun c => c != '[' && c != '$').toString

/-- Whether `m`, perhaps with arguments in brackets, names one of `spreadMoves`. -/
def isSpreadMove (m : Name) : Bool := (spreadMoves.lookup (plainMethod m)).isSome

/-- The name of the method `m` for a call that gives its arguments by the names `names`, where one without a name
is that of its place. A name that no parameter has stays. -/
def spreadKeywords (m : Name) (names : List (Option Name)) : Name :=
  let params := (spreadMoves.lookup (plainMethod m)).getD []
  m ++ "$" ++ ",".intercalate (names.zipIdx.map fun (x, i) => x.getD (params[i]?.getD "none"))

/-- The name of the method `m` of a pointer for a call whose arguments have the names `names`, if it is one with
names of its own: `unsafe_write(copy=x)`, `unsafe_write(init_with=f)`, or one of `spreadMoves`. -/
def pointerKeywords? (m : Name) (names : List (Option Name)) : Option Name :=
  if m == "unsafe_write" && names == [some "copy"] then some "$writeCopy"
  else if m == "unsafe_write" && names == [some "init_with"] then some "$writeMade"
  else if isSpreadMove m && names.any (·.isSome) then some (spreadKeywords m names)
  else none

/-- A call of one of `spreadMoves`: the vectors that it moves, the type of its offsets, and which of its
arguments it has. -/
structure SpreadMove where
  fn : Name
  moved : VectorTy
  offset : NumTy
  given : List Name
  deriving DecidableEq, Repr

/-- The name of the method for the call `s`, which no program can write. -/
def SpreadMove.name (s : SpreadMove) : Name :=
  s!"{s.fn}${s.moved.lane.dtypeName}:{s.moved.length}:{s.offset.dtypeName}:{",".intercalate s.given}"

/-- The call that `SpreadMove.name` gave the name `m`. -/
@[irreducible] def spreadMove? (m : Name) : Option SpreadMove := do
  let [fn, rest] := m.splitOn "$" | none
  guard (isSpreadMove fn)
  let [lane, length, offset, given] := rest.splitOn ":" | none
  pure ⟨fn, ⟨← NumTy.ofDType? lane, ← length.toNat?⟩, ← NumTy.ofDType? offset, given.splitOn ","⟩

/-- The type that the parameter `x` of the call `s` has. A stride is an `Int`. -/
def SpreadMove.paramTy (s : SpreadMove) (x : Name) : Ty :=
  match x with
  | "stride" => .int
  | "offset" => ({ s.moved with lane := s.offset } : VectorTy).ty
  | "mask" => s.moved.mask.ty
  | _ => s.moved.ty

/-- Whether the call `s` writes. -/
def SpreadMove.writes (s : SpreadMove) : Bool := s.given.contains "val"

end MojoGrimoire.Core
