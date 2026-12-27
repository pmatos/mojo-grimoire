import MojoGrimoire.Parse.Infer
import MojoGrimoire.Interp.Run
import MojoGrimoire.Check.Elaboration

/-!
A bare transfer used as a reference target (#102). Compare the pinned
nightly's effects of mutation and destruction, and its first error. Every
accepted source must also pass the check with explicit drops.
-/

namespace MojoGrimoireTest.Parse.BindTransfer

open MojoGrimoire.Core MojoGrimoire.Parse MojoGrimoire.Check MojoGrimoire.Interp

private def decls : List String := [
  "@fieldwise_init", "struct Res(Movable):", "    var id: Int",
  "    def __deinit__(deinit self):", "        print(\"drop\", self.id)",
  "@fieldwise_init", "struct Pair(Movable):", "    var r: Res", "    var k: Int"]

private def go (body : List String) (extra : List String := []) : Option Outcome := do
  let text := decls ++ extra ++ ["def main():"] ++ body.map ("    " ++ ·)
  let p ← (parse ("\n".intercalate text)).toOption
  let source ← SourceProgram.ofCore? p
  match checkProgram p with
  | .error r => pure (.rejected r)
  | .ok _ =>
    let ir ← (checkSource source).toOption
    guard (checkElaborated ir).isOk
    pure (runMain ir.core 100000)

/-- The error of the name of a `ref` that is transferred. -/
private def refused (body : List String) : Option CheckError :=
  match parse ("\n".intercalate (decls ++ ["def main():"] ++ body.map ("    " ++ ·))) with
  | .ok p => match checkProgram p with
    | .error r => some r.error
    | .ok _ => none
  | .error _ => none

/-- The place that such an error names for the name `x`. -/
private def named (x : Name) : Place := .deref unownedPlace (.place (.var x))

private def rejects (e : CheckError) (f := "main") : Option Outcome :=
  some (.rejected ⟨f, e⟩)

-- The last use can be the binding itself. Through a live reference,
-- mutation, replacement and the final drop all refer to the same storage.
#guard go ["var a = Pair(Res(1), 7)", "ref r = a^", "r.k = 5", "print(a.k)"] ==
  some (.finished ["5", "drop 1"])
#guard go ["var p = Res(4)", "print(1)", "ref r = p^", "print(2)"] ==
  some (.finished ["1", "drop 4", "2"])
#guard go ["var p = Pair(Res(4), 7)", "ref r = p.r^", "r = Res(9)", "print(p.r.id)"] ==
  some (.finished ["drop 4", "9", "drop 9"])
#guard go ["var p = Res(4)", "ref r = p^", "var q = p^", "p = Res(12)", "print(r.id)"] ==
  some (.finished ["drop 4", "12", "drop 12"])
#guard go ["var p = Res(1)", "while p.id < 3:", "    ref r = p^", "    r.id += 1", "print(p.id)"] ==
  some (.finished ["3", "drop 3"])
#guard go ["var p: List[Int] = [4]", "ref r = p^", "r[0] = 9", "r.append(8)", "print(p[0], p[1])"] ==
  some (.finished ["9 8"])
#guard go ["var p: List[Int] = [4]", "ref r = p^", "ref q = r[0]", "p.append(8)", "print(q)"] ==
  rejects (.invalidatedReference (.var "q"))

-- A whole-value read at the binding, then only the fields read through r.
-- The old field dies before the sibling read. In a destructor the two
-- fields die in the order of the reads, even through the reference.
#guard go ["var p = Pair(Res(4), 7)", "ref r = p^", "print(r.k)", "print(0)",
    "p.r = Res(5)", "print(p.r.id)"] == some (.finished ["drop 4", "7", "0", "5", "drop 5"])
private def duo := ["@fieldwise_init", "struct Duo(Movable):", "    var a: Res",
  "    var b: Res", "    def __deinit__(deinit self):", "        ref r = self^"]
#guard go ["var a = Duo(Res(1), Res(2))", "print(99)"]
  (duo ++ ["        print(r.b.id, r.a.id)"]) == some (.finished ["2 1", "drop 2", "drop 1", "99"])
#guard go ["var a = Duo(Res(1), Res(2))", "print(99)"]
  (duo ++ ["        print(0)", "        print(r.b.id)"]) ==
  some (.finished ["drop 1", "0", "2", "drop 2", "99"])

-- A movable must be initialized and available for transfer at the
-- binding. Reading the reference later needs the value still present.
#guard go ["var p: Res", "ref r = p^", "p = Res(4)", "print(r.id)"] ==
  rejects (.uninitializedUse (.var "p"))
#guard go ["var p = Res(4)", "var y = p^", "ref r = p^", "p = Res(4)", "print(r.id)"] ==
  rejects (.uninitializedUse (.var "p"))
#guard go ["var p = Res(4)", "ref r = p^", "var y = p^", "print(r.id)"] matches
  some (.rejected ⟨"main", .uninitializedUse _⟩)
#guard go ["var p = Pair(Res(4), 7)", "var y = p.r^", "ref r = p^", "print(r.k)"] matches
  some (.rejected ⟨"main", .uninitializedUse _⟩)
#guard refused ["var p = Res(4)", "ref q = p", "ref r = q^"] == some (.transferFromElement (named "q"))
#guard refused ["var p = Res(4)", "ref r = p^", "var q = r^"] == some (.transferFromElement (named "r"))

-- Only a mutable or owned parameter can lend a movable with ^.
#guard go ["pass"] ["def f(p: Res):", "    ref r = p^"] ==
  rejects (.transferFromBorrowed (.var "p")) "f"
#guard go ["pass"] ["def f(ref p: Res):", "    ref r = p^"] ==
  rejects (.transferFromBorrowed (.var "p")) "f"
#guard go ["var a = Res(4)", "f(a^)"] ["def f(var p: Res):", "    ref r = p^", "    r.id = 9"] ==
  some (.finished ["drop 9"])
#guard go ["var a = Res(4)", "f(a)", "print(a.id)"]
  ["def f(mut p: Res):", "    ref q = p^", "    q.id = 9"] == some (.finished ["9", "drop 9"])
#guard go ["var a = Res(4)", "ref r = f(a)", "r.id = 9", "print(a.id)"]
  ["def f(mut p: Res) -> ref [p] Res:", "    ref q = p^", "    return q"] ==
  some (.finished ["9", "drop 9"])

-- A by-value transfer is just a place, including through an alias
-- or an index. A read Int parameter has no memory origin.
#guard go ["var i = 4", "ref q = i", "ref r = q^", "r = 9", "print(i)"] == some (.finished ["9"])
#guard go ["var l: List[Int] = [1]", "ref r = l[0]^", "r = 9", "print(l[0])"] == some (.finished ["9"])
#guard go ["pass"] ["def f(p: Int):", "    ref r = p^"] == rejects (.escapingReference "f") "f"

-- Type the entire target first. An element then lacks its own origin,
-- even when the container moved.
private def list (body : List String) := go ("var l: List[Res] = [Res(1)]" :: body)
private def first : Place := .index (.var "l") (.int 0)
#guard list ["ref r = l[0]^"] == rejects (.transferFromElement first)
#guard list ["var m = l^", "ref r = l[0]^"] == rejects (.transferFromElement first)
#guard list ["ref r = l[zz]^"] == rejects (.unknownVariable "zz")
#guard list ["ref r = l[0].foo^"] == rejects (.unknownAttribute "Res" "foo")
#guard refused ["var l: List[Res] = [Res(1)]", "ref q = l[0]", "l.append(Res(2))", "ref r = q^"] ==
  some (.transferFromElement (named "q"))

end MojoGrimoireTest.Parse.BindTransfer
