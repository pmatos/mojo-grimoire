import MojoGrimoireTest.Parse.RangeProgram

/-!
The members of a stored String that the model has no operation for yet
are outside the subset (#243). A name that String lacks stays an error.
-/

namespace MojoGrimoireTest.Parse.StringMembers

open MojoGrimoireTest.Parse.RangeProgram

#guard outside ["var s = String(12)", "print(s.find(String(2)))"] 2
#guard outside ["var s = String(12)", "print(s.strip())"] 2
#guard outside ["var s = String(12)", "var f = s.find"] 2
#guard outside ["var s = String(12)", "print(s * 2)"] 2
#guard outside ["var s = String(12)", "print(s.__mul__(2))"] 2
#guard outside ["print(String(12).join([String(1), String(2)]))"] 1
#guard outside ["var xs = [String(1)]", "print(xs[0].count(String(1)))"] 2

-- A modelled member, or one that String lacks, is checked as usual.
#guard prints ["var s = String(12)", "print(s.upper(), s + s)"] ["12 1212"]
#guard rejects ["var s = String(12)", "print(s.nosuch())"] "unknownAttribute"
#guard rejects ["var s = String(12)", "s *= 2"] "missingMethod"
#guard rejects ["var s = String(12)", "var f = s.upper"] "unsupportedBoundMethod"

-- A struct member of the same name is the struct's own.
#guard prints ["var w = W(3)", "print(w.find())"] ["3"]
  ["@fieldwise_init", "struct W(Copyable):", "    var n: Int",
   "    def find(self) -> Int:", "        return self.n"]

end MojoGrimoireTest.Parse.StringMembers
