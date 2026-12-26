import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run

/-!
Tests of imports and of the hash of a value (#1770): `hash(x)`, the
`__hash__` of a struct, the one that a struct derives, and the errors of
both. Each expected outcome is the compiler's (the pinned nightly), as
`tests/sweep/dict/hashing_*.cases.json` record it.
-/

namespace MojoGrimoireTest.Parse.Hashing

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse MojoGrimoire.Interp

/-- What a program that imports `Hasher` declares before its other
declarations: `K` prints its hash. -/
private def pre : List String :=
  ["from std.hash import Hasher",
   "struct K(Hashable):", "    var n: Int",
   "    def __init__(out self, n: Int):", "        self.n = n",
   "    def __hash__[H: Hasher](self, mut hasher: H):", "        print(\"hash\", self.n)",
   "        (self.n % 10).__hash__(hasher)"]

/-- The struct `Q`, without a hash. -/
private def unhashable : List String :=
  ["struct Q:", "    var n: Int", "    def __init__(out self, n: Int):", "        self.n = n"]

/-- The program of the declarations `ds` and a `main` whose body is `body`. -/
private def program (ds body : List String) : Except SyntaxError Program :=
  parse ("\n".intercalate (ds ++ "def main():" :: body.map ("    " ++ ·)))

/-- Runs the program of `ds` and `body`; a syntax error gives `none`. -/
private def runMain (ds body : List String) : Option Outcome :=
  match program ds body with
  | .ok prog => some (run prog 100000)
  | .error _ => none

/-- The error that the checker gives for the program of `ds` and `body`. -/
private def rejection (ds body : List String) : Option CheckError :=
  match program ds body with
  | .ok prog => match checkProgram prog with
    | .error r => some r.error
    | .ok () => none
  | .error _ => none

-- `hash` of a number, a string, and a tuple, a list and an optional value,
-- which give what they hold in order.
#guard runMain [] ["print(hash(1), hash(\"ab\"))", "var l: List[Int] = [1, 2]",
    "print(hash((1, 2)) == hash(l), hash((1, (2, 3))) == hash((1, 2, 3)))",
    "var o: Optional[Int] = 3", "print(hash(o) == hash((1, 3)))"] ==
  some (.finished ["7121024052126637824 1357097594928257740", "True True", "True"])

-- A struct's own `__hash__` says what is hashed, also as a part.
#guard runMain pre ["var k = K(13)", "print(hash(k) == hash(3))", "print(hash((K(1), 2)) == hash((1, 2)))"] ==
  some (.finished ["hash 13", "True", "hash 1", "True"])

-- A struct without one gives its fields; one with a field without a hash
-- may be declared, and not hashed.
#guard runMain ["struct P(Hashable):", "    var a: Int", "    var b: Bool",
    "    def __init__(out self):", "        self.a = 7", "        self.b = True"]
    ["print(hash(P()) == hash((7, True)))"] == some (.finished ["True"])
private def partly : List String :=
  unhashable ++ ["struct P(Hashable):", "    var q: Q",
    "    def __init__(out self):", "        self.q = Q(1)"]
#guard runMain partly ["print(1)"] == some (.finished ["1"])
#guard runMain (partly ++ ["struct R(Hashable):", "    var p: P",
    "    def __init__(out self):", "        self.p = P()"]) ["print(1)"] == some (.finished ["1"])
#guard (rejection partly ["print(hash(P()))"]).isSome

#guard runMain (partly ++ ["def never():", "    print(hash(P()))"]) ["print(1)"] ==
  some (.finished ["1"])

-- A program makes a hasher of its own by `DefaultHasher()`. `update` takes the
-- bytes of a text as the hash of the text does, and `finish` only reads.
private def hasher : List String := ["from std.hash import DefaultHasher"]
#guard runMain hasher ["var h = DefaultHasher()", "h.update(\"ab\".as_bytes())",
    "print(h.finish() == hash(\"ab\"), h.finish() == hash(\"ab\"))"] ==
  some (.finished ["True True"])
#guard runMain hasher ["var h = DefaultHasher()", "var n = 1", "n.__hash__(h)",
    "h._update_with_simd(2)", "print(h^.finish() == hash((1, 2)))"] == some (.finished ["True"])
#guard runMain hasher ["print(hash[HasherType=DefaultHasher](1) == hash(1))"] ==
  some (.finished ["True"])
#guard (rejection hasher ["var h = DefaultHasher()", "h.update(\"ab\")"]) matches some (.typeMismatch ..)
#guard (rejection hasher ["var h = DefaultHasher()", "var g = h.copy()"]) matches some (.notCopyable ..)
#guard (rejection hasher ["var h = DefaultHasher()", "(3).__hash__(h)"]) matches
  some (.unknownAttribute ..)
#guard (rejection [] ["var h = DefaultHasher()"]) matches some (.unknownVariable ..)

-- `hash` takes one value of a type that conforms to `Hashable`.
#guard (rejection unhashable ["print(hash(Q(1)))"]) matches some (.typeMismatch ..)
#guard (rejection [] ["print(hash(1, 2))"]) matches some (.arityMismatch ..)
#guard (rejection [] ["print(hash(None))"]) matches some (.typeMismatch ..)
#guard (rejection [] ["var x: Int = hash(1)"]) matches some (.typeMismatch ..)

-- `Hasher` is known where the file imports it, before or after its use.
#guard (parse ("\n".intercalate (pre.drop 1 ++ ["def main():", "    print(hash(K(2)))",
    "from std.hash import Hasher"]))).isOk
#guard (rejection (pre.drop 1) ["print(1)"]) matches some (.unknownVariable ..)

-- The forms of an import, and those outside the subset.
private def reads (line : String) : Bool := (program [line] ["print(1)"]).isOk
#guard reads "from std.hash import Hasher, hash"
#guard reads "from std.hash import (Hasher, hash,)"
#guard reads "from std.collections.optional import Optional"
#guard !reads "from std.hash import Hasher,"
#guard !reads "from std.hash import Hasher as H"
#guard !reads "from std.hash import Nothing"
#guard (rejection ["from std.hash import Hasher", "def Hasher():", "    pass"] ["print(1)"]) matches some (.duplicate ..)

-- The `__hash__` of a type of the library takes one hasher that can change, and
-- needs a hash of each part. A view gives its length first.
#guard runMain hasher ["var xs = [1, 2]", "var h = DefaultHasher()", "xs.__hash__(hasher=h)",
  "print(h.finish() == hash(xs), hash(xs[:]) == hash([2, 1, 2]))"] == some (.finished ["True True"])
#guard (rejection hasher ["var xs = [1]", "xs.__hash__()"]) matches some (.arityMismatch ..)
#guard (rejection hasher ["var xs = [1]", "xs.__hash__(DefaultHasher())"]) matches some (.immutablePlace ..)
#guard (rejection hasher ["var xs = [1]", "var n = 1", "xs.__hash__(n)"]) matches some (.typeMismatch ..)
#guard (rejection (hasher ++ unhashable) ["var o = Optional(Q(1))", "var h = DefaultHasher()", "o.__hash__(h)"])
  matches some (.violatedConstraint ..)

end MojoGrimoireTest.Parse.Hashing
