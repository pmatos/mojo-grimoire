import MojoGrimoire.Core.HelperNames

/-!
The functions of `std.sys.intrinsics` that read and write the lanes of a vector each at its own
place in memory, the hints to the optimizer, and the options of `prefetch` (#2512), as
declarations in the language itself. The rule is in `tests/sweep/vector-memory/README.md`.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The declaration of `f`, one of `vectorMemoryNames`, with the parameters and arguments `head`:
the lines `lanes` are what it does for each lane `i` of its `size` that the mask has, after the lines
`first` and before the lines `last`. More than one lane takes an instruction of the machine, which
compile-time code cannot run and which some calls do not fit (`fits`). -/
def eachLaneSource (f : Name) (head : String) (lanes : List String) (first last : List String := [])
    (fits : List String := []) (size : String := "size") : String :=
  let block (n : Nat) (lines : List String) : String :=
    String.join (lines.map fun l => String.ofList (List.replicate n ' ') ++ l ++ "\n")
  s!"\ndef {heldInstruction f}():\n    pass\n\ndef {f}{head}:\n" ++ block 4 first ++
    s!"    comptime if {size} != 1:\n" ++ block 8 (fits.map ("comptime assert " ++ ·) ++ [s!"{heldInstruction f}()"]) ++
    s!"    for i in range(Int({size})):\n        if mask[i]:\n" ++ block 12 lanes ++ block 4 last

/-- The texts of `vectorMemoryNames`. A lane that the mask leaves out reads and writes no
memory. Lanes are written from the first to the last, so that the last of two at one place stays. -/
def vectorMemorySources : List (Name × String) :=
  let mask := "mask: SIMD[DType.bool, size]"
  let every := "mask: SIMD[DType.bool, simd_width] = SIMD[DType.bool, simd_width](fill=True)"
  let address := "(unsafe_from_address=Int(base[i]))"
  [("masked_load", eachLaneSource "masked_load" ("[dtype: DType, //, size: SIMDLength, alignment: Int = 1]" ++
      s!"(addr: ImmPointer[Scalar[dtype], _], {mask}, passthrough: SIMD[dtype, size]) -> SIMD[dtype, size]")
      ["result[i] = addr.unsafe_offset(i)[]"] ["var result = passthrough"] ["return result"] ["alignment != 0"]),
   ("masked_store", eachLaneSource "masked_store" ("[size: SIMDLength, alignment: Int = 1]" ++
      s!"(value: SIMD, addr: MutPointer[Scalar[value.dtype], _], {mask})")
      ["addr.unsafe_offset(i)[] = value[i]"] (fits := ["alignment != 0", "value.length == size"])),
   ("compressed_store", eachLaneSource "compressed_store" ("[dtype: DType, size: SIMDLength]" ++
      s!"(value: SIMD[dtype, size], addr: MutPointer[Scalar[dtype], _], {mask})")
      ["addr.unsafe_offset(count)[] = value[i]", "count += 1"] ["var count = 0"]),
   ("strided_load", eachLaneSource "strided_load" ("[dtype: DType, //, simd_width: SIMDLength, *, invariant: Bool = False]" ++
      s!"(addr: ImmPointer[Scalar[dtype], _], stride: Int, {every}) -> SIMD[dtype, simd_width]")
      ["result[i] = addr.unsafe_offset(i * stride)[]"] ["var result = SIMD[dtype, simd_width](0)"] ["return result"]
      (size := "simd_width")),
   ("strided_store", eachLaneSource "strided_store" ("[dtype: DType, //, simd_width: SIMDLength]" ++
      s!"(value: SIMD[dtype, simd_width], addr: MutPointer[Scalar[dtype], _], stride: Int, {every})")
      ["addr.unsafe_offset(i * stride)[] = value[i]"] (size := "simd_width")),
   ("gather", eachLaneSource "gather" ("[dtype: DType, size: SIMDLength, //, *, invariant: Bool = False, alignment: Int = 0]" ++
      s!"(var base: SIMD[DType.int, size], {mask}, passthrough: SIMD[dtype, size]) -> SIMD[dtype, size]")
      [s!"result[i] = ImmPointer[Scalar[dtype], ImmUntrackedOrigin]{address}[]"] ["var result = passthrough"] ["return result"]),
   ("scatter", eachLaneSource "scatter" ("[dtype: DType, size: SIMDLength, //, alignment: Int = 0]" ++
      s!"(value: SIMD[dtype, size], var base: SIMD[DType.int, size], {mask})")
      [s!"MutPointer[Scalar[dtype], MutUntrackedOrigin]{address}[] = value[i]"])]

/-- The texts of `hintNames`: a hint gives its argument as it is. That of `expect` is for whole
numbers, a trait that no program can name (`MojoGrimoire.Comptime.isWhole`), and an `assume` that does not
hold is outside the subset. -/
def hintSources : List (Name × String) :=
  ["likely", "unlikely"].map (fun f => (f, s!"\ndef {f}(val: Bool) -> Bool:\n    return val\n")) ++
  [("expect", "
trait _triviallyWhole(AnyType):
    pass

def expect[T: TrivialRegisterPassable, //, expected_val: T](val: T) -> T:
    comptime assert conforms_to(T, _triviallyWhole)
    return val
"), ("assume", s!"
def assume(val: Bool):
    if not val:
        _outside(\"{crashReport}an `assume` that does not hold\")
")]

/-- The text of a type `name` of `prefetchParts`, a number for each of `values`. Each
value has an older name in capital letters. -/
def prefetchPartSource (name : Name) (values : List (Name × Nat)) (body : String := "") : String := s!"
struct {name}(TrivialRegisterPassable):
    var value: Int32

    def __init__(out self, value: Int):
        self.value = Int32(value)
" ++ String.join (values.map fun (x, k) => s!"    comptime {x} = Self({k})\n    comptime {x.toUpper} = Self({k})\n") ++ body

/-- The texts of `prefetchParts`. -/
def prefetchPartSources : List (Name × String) :=
  [("PrefetchRW", prefetchPartSource "PrefetchRW" [("read", 0), ("write", 1)] "
    def __eq__(self, other: Self) -> Bool:
        return self.value == other.value
"), ("PrefetchLocality", prefetchPartSource "PrefetchLocality" [("none", 0), ("low", 1), ("medium", 2), ("high", 3)]),
   ("PrefetchCache", prefetchPartSource "PrefetchCache" [("instruction", 0), ("data", 1)])]

/-- The text of `PrefetchOptions`: reading soon, into the cache for data. Each method gives the
options with one field changed. -/
def prefetchOptionsSource : String := "
struct PrefetchOptions(TrivialRegisterPassable):
    var rw: PrefetchRW
    var locality: PrefetchLocality
    var cache: PrefetchCache

    def __init__(out self):
        self.rw = PrefetchRW(0)
        self.locality = PrefetchLocality(3)
        self.cache = PrefetchCache(1)
" ++ String.join ([("for_read", "rw", "PrefetchRW(0)"), ("for_write", "rw", "PrefetchRW(1)"),
      ("no_locality", "locality", "PrefetchLocality(0)"), ("low_locality", "locality", "PrefetchLocality(1)"),
      ("medium_locality", "locality", "PrefetchLocality(2)"), ("high_locality", "locality", "PrefetchLocality(3)"),
      ("to_data_cache", "cache", "PrefetchCache(1)"), ("to_instruction_cache", "cache", "PrefetchCache(0)")].map
    fun (m, field, value) => s!"
    def {m}(self) -> Self:
        var result = self
        result.{field} = {value}
        return result
")

/-- The text of each name of `std.sys.intrinsics` that this module has. -/
def intrinsicsSources : List (Name × String) :=
  ("PrefetchOptions", prefetchOptionsSource) :: vectorMemorySources ++ hintSources ++ prefetchPartSources

end MojoGrimoire.Parse
