import MojoGrimoire.Core.Hash

/-!
Hashes that the pinned Mojo prints with `print(hash(x))` (#1770).
-/

namespace MojoGrimoireTest.Core.Hash

open MojoGrimoire.Core

private def hashed (f : Hasher → Hasher) : UInt64 := (f {}).finish

private def int (k : IntKind) (n : Int) : UInt64 := hashed (·.number (.int (.ofInt k n)))

private def bits (f : FloatFormat) (n : Nat) : UInt64 := hashed (·.number (.float (.ofBits f n)))

-- Integers of each width, without sign extension.
#guard int .int 1 == 7121024052126637824
#guard int .int (-1) == 3480139124131340807
#guard int .int32 (-1) == 3690585083486137738
#guard int .uint8 200 == 12141324624466428223
#guard int .int8 (-56) == 12141324624466428223
#guard int .uint128 (2 ^ 100) == 3138280849316865586
#guard int .int128 (-1) == 11199890586389833974
#guard int .uint128 (3 + 5 * 2 ^ 64) == 10211549909473693863
#guard int .int256 (-1) == 17522107111403053621
#guard int .uint256 (2 ^ 200) == 12851898226041255959
#guard int .int256 1 == 1160009272114074316
#guard int .uint256 7 == 9168589875806150882
#guard int .uint256 (3 * 2 ^ 192 + 5 * 2 ^ 128 + 7 * 2 ^ 64 + 9) == 15946596544239177356

-- Truth values, of either type.
#guard hashed (·.bool true) == 7121024052126637824
#guard hashed (·.bool false) == 14824966480498192933
#guard hashed (·.number (.bool true)) == 7121024052126637824

-- Floating-point numbers: 1.5, the two zeros, infinities and a NaN.
#guard bits .float64 0x3ff8000000000000 == 5099020174652265565
#guard hashed (·.number (.literal (.finite (3 / 2)))) == 5099020174652265565
#guard bits .float32 0x3fc00000 == 13132675331935815936
#guard bits .float16 0x3e00 == 17170570249477226196
#guard bits .bfloat16 0xbfc0 == 10847168066554093866
#guard bits .e4m3fn 0xbc == 17315650066516995391
#guard bits .e5m2fnuz 0xc2 == 7078125925854573659
#guard [FloatFormat.float64, .float32, .float16, .bfloat16, .e5m2, .e4m3fn].all fun f =>
  bits f 0 == 14824966480498192933 && bits f f.signBit == 14824966480498192933
#guard bits .float64 0x7ff0000000000000 == 9234980650946277118
#guard bits .float64 0xfff0000000000000 == 1612887792507850670
#guard bits .float64 0x7ff8000000000000 == 11393053790779601317
#guard bits .e5m2fnuz 0x80 == 2347777643824349647

-- The first `n` letters of the alphabet, repeated, for `n` from 0 to 39
-- (`t_strs` of `tests/sweep/set`).
private def letters (n : Nat) : String :=
  String.ofList ((List.range n).map fun i => Char.ofNat (97 + i % 26))

#guard (List.range 40).map (fun n => hashed (·.text (letters n))) == [
  11583516797109448887, 12818954954410788605, 1357097594928257740, 1671071436193132867,
  17048792051458994570, 706713506885478268, 7477858947248318412, 15934167354431184035,
  8535989005055392797, 3705427243736962859, 44624020435882836, 14732164028798436881,
  3784895114976077095, 12499591808620117112, 13528058710647510475, 1692874644676814370,
  317303733222484784, 16517910536325042055, 1126684908268924821, 11038437726951542664,
  13169258789138710172, 16807931362179449128, 328890062995182652, 5159617308858265982,
  6090785702161125017, 3578736365864677611, 8851793023388013619, 2553988826216886967,
  6462940478025810864, 6100820879015744045, 2820289369377117062, 3221217380464746545,
  9531898194545934315, 3497763674728222389, 13831028577323867499, 14741262547047394160,
  3508266223001500290, 9594420338090807970, 15233925119822316265, 16679580280911296309]

-- The parts of `(1, 2)`, `([1, 2], 3)`, `("abc", "", 5)`, `Optional(3)` and
-- an empty `Optional`, in order.
#guard hashed (fun h => (h.word 1).word 2) == 14896942961954214815
#guard hashed (fun h => ((h.word 1).word 2).word 3) == 15835895694046543931
#guard hashed (fun h => ((h.text "abc").text "").word 5) == 4628824743751622316
#guard hashed (fun h => (h.word 1).word 3) == 7967685112901876051
#guard hashed (·.word 0) == 14824966480498192933

-- A text is hashed as its bytes.
#guard hashed (·.bytes "aé".toUTF8) == hashed (·.text "aé")
#guard hashed (·.bytes ⟨#[]⟩) == hashed (·.text "")

-- Sets of integers: `{1}`, `{1, 2}`, `{1, 2, 3}`, an empty one, and
-- `[{1}, {2, 3}]`.
private def setOf (h : Hasher) (ns : List Int) : Hasher := h.elements (ns.map (int .int))

#guard hashed (setOf · [1]) == 17934450795672978880
#guard hashed (setOf · [1, 2]) == 6582412292886943547
#guard hashed (setOf · [2, 1]) == 6582412292886943547
#guard hashed (setOf · [1, 2, 3]) == 1110098021471938507
#guard hashed (setOf · []) == 14824966480498192933
#guard hashed (fun h => setOf (setOf h [1]) [2, 3]) == 17756583310875090601

end MojoGrimoireTest.Core.Hash
