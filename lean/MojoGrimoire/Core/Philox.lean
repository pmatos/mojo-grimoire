/-!
The numbers that `std.random` draws (#2048), by the block function Philox4x32
of Salmon, Moraes, Dror and Shaw (*Parallel random numbers: as easy as 1, 2,
3*, 2011). The rule is in `tests/sweep/random/README.md`.
-/

namespace MojoGrimoire.Core

/-- Four words of 32 bits, the lowest one first. -/
structure Block where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  deriving DecidableEq, Repr

/-- The number of 128 bits `n` as four words. -/
def Block.ofNat (n : Nat) : Block :=
  let word (i : Nat) := UInt32.ofNat (n >>> (32 * i))
  ⟨word 0, word 1, word 2, word 3⟩

/-- The word at `i`; that at 3 for any greater `i`. -/
def Block.word (x : Block) : Nat → UInt32
  | 0 => x.a
  | 1 => x.b
  | 2 => x.c
  | _ => x.d

/-- One round of Philox4x32 with the key words `k` and `l`. -/
def Block.round (x : Block) (k l : UInt32) : Block :=
  let p := 0xD2511F53 * x.a.toUInt64
  let q := 0xCD9E8D57 * x.c.toUInt64
  ⟨(q >>> 32).toUInt32 ^^^ x.b ^^^ k, q.toUInt32, (p >>> 32).toUInt32 ^^^ x.d ^^^ l, p.toUInt32⟩

/-- `rounds` rounds of Philox4x32 on `x`. Each round has a key of its own, made
of the one before. -/
def Block.rounds (x : Block) (k l : UInt32) : (rounds : Nat) → Block
  | 0 => x
  | n + 1 => (x.round k l).rounds (k + 0x9E3779B9) (l + 0xBB67AE85) n

/-- The block that the key `key` gives for the counter `counter`, a number of
128 bits. There is always a first round. -/
def philox (rounds : Nat) (key : UInt64) (counter : Nat) : Block :=
  (Block.ofNat counter).rounds key.toUInt32 (key >>> 32).toUInt32 (max 1 rounds)

/-- The state of the generator that a program shares: its key, and how many
numbers were drawn since the key was set. -/
structure SharedRandom where
  key : UInt64 := 0
  drawn : Nat := 0
  deriving DecidableEq, Repr

/-- The next number of 64 bits, and the state after it. Each block gives two
numbers, and the first word of a number is its high half. -/
def SharedRandom.next (s : SharedRandom) : UInt64 × SharedRandom :=
  let block := philox 10 s.key (s.drawn / 2)
  let i := 2 * (s.drawn % 2)
  ((block.word i).toUInt64 <<< 32 ||| (block.word (i + 1)).toUInt64, { s with drawn := s.drawn + 1 })

end MojoGrimoire.Core
