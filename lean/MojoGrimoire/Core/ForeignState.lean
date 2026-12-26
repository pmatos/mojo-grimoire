/-!
What the C library keeps between two calls of its functions (#2086): the
number of the last error, the output that it has not written yet, its open
files, where `strtok` goes on, the state of `rand`, and what it calls at the end.
-/

namespace MojoGrimoire.Core

/-- A file that C opened with `fopen`: the address by which the program names
it, its descriptor, and whether a read came to its end or failed. -/
structure OpenStream where
  address : Nat
  descriptor : Nat
  atEnd : Bool := false
  failed : Bool := false
  deriving DecidableEq, Repr

/-- The state of the C library. -/
structure ForeignState where
  /-- The number of the last error, C's `errno`. -/
  error : Int := 0
  /-- What C wrote to the standard output and still keeps. -/
  output : ByteArray := .empty
  streams : List OpenStream := []
  /-- The address where the next call of `strtok` with no text goes on. -/
  word : Nat := 0
  /-- The last 31 numbers of the sequence of `rand`, the newest first. -/
  random : List Nat := []
  /-- The texts of the program that C can read, with their addresses. -/
  texts : List (String × Nat) := []
  /-- The functions of the program that C got, with their addresses. -/
  functions : List (String × Nat) := []
  /-- The variables of the environment whose text, `NAME=value`, C has in memory, with its address. -/
  variables : List (String × Nat) := []
  /-- The functions of the program that are called at its end, the first one first. -/
  atEnd : List String := []
  deriving DecidableEq

/-- How many bytes of output C keeps before it writes them. -/
def outputKept : Nat := 4096

/-- The sequence of `rand` after `srand(seed)`: 31 numbers made of the seed by
multiplications modulo 2^31 - 1, moved on 310 times. -/
def randomFrom (seed : Nat) : List Nat :=
  let modulus := 2147483647
  -- C divides with signed numbers, whose remainder may be below 0.
  let step (n : Nat) : Nat := (16807 * n) % modulus
  let first : Nat := if seed == 0 then 1 else seed
  let signed : Int := if first ≥ 2 ^ 31 then first - 2 ^ 32 else first
  let second := ((16807 * signed) % modulus).toNat
  let made := (List.range 29).foldl (fun ns _ => step (ns.headD 0) :: ns) [second, first]
  -- The three oldest numbers come again before the sums start.
  let made := (made.drop 28).reverse.foldl (fun ns n => n :: ns) made |>.take 31
  (List.range 310).foldl (fun ns _ => next ns) made
where
  /-- The sequence with its next number: the sum of those 3 and 31 back. -/
  next (ns : List Nat) : List Nat := (((ns.getD 30 0) + (ns.getD 2 0)) % 2 ^ 32 :: ns).take 31

/-- The next number of `rand`, and the sequence after it. -/
def nextRandom (ns : List Nat) : Nat × List Nat :=
  let ns := randomFrom.next (if ns.isEmpty then randomFrom 1 else ns)
  (ns.headD 0 / 2, ns)

end MojoGrimoire.Core
