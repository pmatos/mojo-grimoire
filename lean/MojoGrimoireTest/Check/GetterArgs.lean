import MojoGrimoire.Check.Elaboration
import MojoGrimoire.Parse.Subset

/-!
The argument of a subscript of a struct that is a call returning a
reference, with releases around it (#38). The compiler types such an
argument by reference before it reads it, so a key that is not
implicitly copyable passes, as it does before the releases are explicit.
Each program here runs at the pinned compiler, which prints the value of
the subscript.
-/

namespace MojoGrimoireTest.Check.GetterArgs

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Parse

/-- The source passes `checkSource` and its elaboration passes
`checkElaborated`. -/
private def rechecks (src : String) : Bool :=
  match parseSubset src with
  | .error _ => false
  | .ok p => match SourceProgram.ofCore? p with
    | none => false
    | some s => (checkSource s).toOption.any fun ir => (checkElaborated ir).isOk

/-- The arguments of a subscript whose index is a call, or a method call,
with releases around it. -/
private def wrappedIndex : List Expr → Bool
  | [_, .withDrops (.call ..) pre early post] | [_, .withDrops (.method ..) pre early post] =>
    !(pre ++ early ++ post).isEmpty
  | _ => false

mutual
/-- Whether `e` holds a subscript of a struct whose index is wrapped
(`wrappedIndex`). -/
private def holdsWrapped : Expr → Bool
  | .call g args => (g.endsWith "__getitem__" && wrappedIndex args) || anyWrapped args
  | .withDrops e _ _ _ => holdsWrapped e
  | .binary _ a b => holdsWrapped a || holdsWrapped b
  | _ => false

/-- Whether one of `es` holds such a subscript. -/
private def anyWrapped : List Expr → Bool
  | [] => false
  | e :: es => holdsWrapped e || anyWrapped es
end

/-- The elaborated body of the function `f` holds such a subscript. -/
private def wrapsIndex (f : Name) (src : String) : Bool :=
  match parseSubset src with
  | .error _ => false
  | .ok p => ((elabProgram p).funs.find? (·.name == f)).any fun fd => fd.body.any fun
    | .print es => anyWrapped es
    | .decl _ _ (some e) | .ifElse e _ _ | .ret (some e) => holdsWrapped e
    | _ => false

private def header : String :=
  "@fieldwise_init\nstruct Key(Movable):\n    var v: Int\n\n" ++
  "@fieldwise_init\nstruct Res(Movable):\n    var v: Int\n\n" ++
  "@fieldwise_init\nstruct C(Movable):\n    var k: Int\n" ++
  "    def __getitem__(self, k: Key) -> Int:\n        return self.k + k.v\n\n" ++
  "@fieldwise_init\nstruct Box(Movable):\n    var v: Int\n" ++
  "    def key(self, ref a: Key, r: Res) -> ref [a] Key:\n        return a\n\n" ++
  "def pick(ref a: Key, b: Res) -> ref [a] Key:\n    return a\n\n"

private def locals : String :=
  "def main():\n    var c = C(1)\n    var k = Key(2)\n    var r = Res(3)\n"

/-- Prints 3. -/
private def printed : String := header ++ locals ++ "    print(c[pick(k, r)])\n"

/-- Prints 3. -/
private def declared : String := header ++ locals ++ "    var n = c[pick(k, r)]\n    print(n)\n"

/-- Prints 4. -/
private def summed : String := header ++ locals ++ "    print(c[pick(k, r)] + 1)\n"

/-- Prints 1. -/
private def tested : String := header ++ locals ++ "    if c[pick(k, r)] > 0:\n        print(1)\n"

/-- Prints 2: the key is a temporary that the reference points into. -/
private def temporary : String :=
  header ++ "def main():\n    var c = C(1)\n    var r = Res(3)\n    print(c[pick(Key(1), r)])\n"

/-- Prints 6: the index is a method call. -/
private def method : String :=
  header ++ "def main():\n    var c = C(1)\n    var r = Res(3)\n    var b = Box(0)\n" ++
    "    print(c[b.key(Key(5), r)])\n"

/-- Prints 3: an owned parameter dies at the index of a returned subscript. -/
private def returned : String :=
  header ++ "def g(c: C, var r: Res) -> Int:\n    var k = Key(2)\n    return c[pick(k, r)]\n\n" ++
  "def main():\n    var c = C(1)\n    print(g(c, Res(3)))\n"

#guard wrapsIndex "main" printed && rechecks printed
#guard wrapsIndex "main" declared && rechecks declared
#guard wrapsIndex "main" summed && rechecks summed
#guard wrapsIndex "main" tested && rechecks tested
#guard wrapsIndex "main" temporary && rechecks temporary
#guard wrapsIndex "main" method && rechecks method
#guard wrapsIndex "g" returned && rechecks returned

end MojoGrimoireTest.Check.GetterArgs
