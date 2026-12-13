import MojoGrimoire.Core.StringCase

/-!
String case conversions observed at both optimization levels (#238).
-/

namespace MojoGrimoireTest.Core.StringCase

open MojoGrimoire.Core

-- Binary search relies on disjoint source intervals, gaps included.
private def ordered (mappings : Array CaseMapping) : Bool :=
  Nat.all (mappings.size - 1) fun i h => mappings[i].last < mappings[i + 1].first

#guard ordered uppercaseMappings
#guard ordered lowercaseMappings

#guard stringUpper "" == ""
#guard stringLower "" == ""
#guard stringUpper "aZ 19_!\x00z" == "AZ 19_!\x00Z"
#guard stringLower "aZ 19_!\x00Z" == "az 19_!\x00z"

-- Expansions can have two or three scalars, including combining marks.
#guard stringUpper "Straße ﬃ ΐ" == "STRASSE FFI Ι\u0308\u0301"
#guard stringLower "İIıi" == "i\u0307iıi"
#guard stringUpper "İIıi" == "İIII"
#guard stringUpper "ﬓ ﬀ" == "ՄՆ FF"

-- Neighbours never select a final sigma or compose a combining mark.
#guard stringUpper "Σ ΟΣ ΟΣΑ ς" == "Σ ΟΣ ΟΣΑ Σ"
#guard stringLower "Σ ΟΣ ΟΣΑ ς" == "σ οσ οσα ς"
#guard stringUpper "é e\u0301" == "É E\u0301"

-- Alternating pairs, title case and gaps between contiguous ranges.
#guard stringUpper "ĀāĂăĄą" == "ĀĀĂĂĄĄ"
#guard stringLower "ĀāĂăĄą" == "āāăăąą"
#guard stringUpper "ŉ ǅ ǆ" == "ʼN Ǆ Ǆ"
#guard stringLower "ŉ ǅ ǆ" == "ŉ ǆ ǆ"
#guard stringUpper "ö÷ø" == "Ö÷Ø"
#guard stringLower "Ö×Ø" == "ö×ø"

-- Supplementary planes include letters as well as uncased scalars.
#guard stringUpper "𐐀𐐨 🐒" == "𐐀𐐀 🐒"
#guard stringLower "𐐀𐐨 🐒" == "𐐨𐐨 🐒"

-- The first and last non-ASCII entries and the scalars just above the tables.
private def scalar (n : Nat) : String := String.singleton (Char.ofNat n)

#guard stringUpper "µ" == "Μ"
#guard stringLower "À" == "à"
#guard stringUpper (scalar 0x1E943) == scalar 0x1E921
#guard stringUpper (scalar 0x1E944) == scalar 0x1E944
#guard stringLower (scalar 0x1E921) == scalar 0x1E943
#guard stringLower (scalar 0x1E922) == scalar 0x1E922

end MojoGrimoireTest.Core.StringCase
