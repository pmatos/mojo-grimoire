import MojoGrimoire.Elab.Program

/-!
Tests of ASAP elaboration: small bodies, each with the drops that Mojo's
destruction points put in it. Each is written in Mojo in its comment. `Res`
is a struct with a destructor, `Pair` holds two of them, and `show` and
`consume` borrow and take a `Res`.
-/

namespace MojoGrimoireTest.Elab

open MojoGrimoire.Core MojoGrimoire.Elab

private def v (x : Name) : Place := .var x
private def fld (x f : Name) : Place := .field (.var x) f
private def res : Ty := .struct "Res"
private def newRes (x : Name) (n : Int) : Stmt := .decl x res (some (.call "Res" [.int n]))
private def showS (p : Place) : Stmt := .expr (.call "show" [.place p])
private def consumeS (x : Name) : Stmt := .expr (.call "consume" [.transfer (v x)])
private def say (s : String) : Stmt := .print [.str s]
/-- `show(p)` that destroys `p`, a parameter, once `show` returns (#407). -/
private def showD (p : Place) : Stmt := .expr (.withDrops (.call "show" [.place p]) [] [p] [])

/-- A function body, elaborated with the `var` parameters `params`. -/
private def body (b : List Stmt) (params : List Param := []) : List Stmt :=
  (elabFun { structs := [], funs := [] } ⟨"f", params, .noneType, b, none, false⟩).body

-- `var a = Res(1); print("x")`: `a` is never used, so it dies at once.
#guard body [newRes "a" 1, say "x"] == [newRes "a" 1, .drop (v "a"), say "x"]

-- `var a = Res(1); var b = Res(2); show(a); show(b)`: each dies after its
-- last use.
#guard body [newRes "a" 1, newRes "b" 2, showS (v "a"), showS (v "b")] ==
  [newRes "a" 1, newRes "b" 2, showS (v "a"), .drop (v "a"), showS (v "b"), .drop (v "b")]

-- `both(b, a)` after both: they die together, the last declared first.
#guard body [newRes "a" 1, newRes "b" 2,
    .expr (.call "both" [.place (v "b"), .place (v "a")])] ==
  [newRes "a" 1, newRes "b" 2, .expr (.call "both" [.place (v "b"), .place (v "a")]),
    .drop (v "b"), .drop (v "a")]

-- `consume(a^)`: a moved value is not destroyed here.
#guard body [newRes "a" 1, consumeS "a"] == [newRes "a" 1, consumeS "a"]

-- `a = Res(2)` before any use: the first value dies at its declaration, the
-- second after its last use.
#guard body [newRes "a" 1, .assign (v "a") (.call "Res" [.int 2]), showS (v "a")] ==
  [newRes "a" 1, .drop (v "a"), .assign (v "a") (.call "Res" [.int 2]), showS (v "a"),
    .drop (v "a")]

-- `a = f(a^)`, then nothing: the new value dies at once.
#guard body [newRes "a" 1, .assign (v "a") (.call "f" [.transfer (v "a")])] ==
  [newRes "a" 1, .assign (v "a") (.call "f" [.transfer (v "a")]), .drop (v "a")]

-- `a = f(g(a))`, then nothing: `g` destroys the old value once it is done,
-- and the new value still dies at once (#92).
#guard body [newRes "a" 1, .assign (v "a") (.call "f" [.call "g" [.place (v "a")]])] ==
  [newRes "a" 1,
    .assign (v "a") (.call "f" [.withDrops (.call "g" [.place (v "a")]) [] [] [v "a"]]),
    .drop (v "a")]

-- `if c: consume(a^) else: print("no")`: the branch that does not use `a`
-- destroys it first.
#guard body [newRes "a" 1, .ifElse (.bool true) [consumeS "a"] [say "no"]] ==
  [newRes "a" 1, .ifElse (.bool true) [consumeS "a"] [.dropIfPresent (v "a"), say "no"]]

-- `if a.id > 0: print("pos") else: print("neg")`: `a` dies inside the test,
-- once `>` has read `a.id`.
#guard body [newRes "a" 1,
    .ifElse (.binary .gt (.place (fld "a" "id")) (.int 0)) [say "pos"] [say "neg"]] ==
  [newRes "a" 1,
    .ifElse (.withDrops (.binary .gt (.place (fld "a" "id")) (.int 0)) [v "a"] [] [])
      [say "pos"] [say "neg"]]

-- `if show(a): print("pos")`: a value used by reference in the test dies at
-- the start of each branch.
#guard body [newRes "a" 1, .ifElse (.call "show" [.place (v "a")]) [say "pos"] []] ==
  [newRes "a" 1, .ifElse (.call "show" [.place (v "a")]) [.dropIfPresent (v "a"), say "pos"]
    [.dropIfPresent (v "a")]]

-- `print(show(a), b.id)`: `a` dies once `show` returns, before `print`, and
-- `b` once `print` is done.
#guard body [newRes "a" 1, newRes "b" 2,
    .print [.call "show" [.place (v "a")], .place (fld "b" "id")]] ==
  [newRes "a" 1, newRes "b" 2,
    .print [.withDrops (.call "show" [.place (v "a")]) [] [] [v "a"], .place (fld "b" "id")],
    .drop (v "b")]

-- `while i < 3: show(a); i = i + 1`, then `print(i)`: `a` lives through the
-- loop and dies after it. A number ends as any other value does: the old
-- value of `i` once `+` has read it, the last one after `print` (#1592).
#guard
  let loop (next : Expr) := Stmt.whileLoop (.binary .lt (.place (v "i")) (.int 3))
    [showS (v "a"), .assign (v "i") next]
  let next := Expr.binary .add (.place (v "i")) (.int 1)
  body [newRes "a" 1, .decl "i" .int (some (.int 0)), loop next, .print [.place (v "i")]] ==
    [newRes "a" 1, .decl "i" .int (some (.int 0)), loop (.withDrops next [v "i"] [] []),
      .dropIfPresent (v "a"), .print [.place (v "i")], .drop (v "i")]

-- `while ...: var t = Res(i); show(t)`: a value declared in the loop dies in
-- the same iteration.
#guard
  let c := Expr.binary .lt (.place (v "i")) (.int 3)
  body [.decl "i" .int (some (.int 0)), .whileLoop c [newRes "t" 0, showS (v "t")]] ==
    [.decl "i" .int (some (.int 0)), .whileLoop c [newRes "t" 0, showS (v "t"), .drop (v "t")],
      .dropIfPresent (v "i")]

-- `def f(var r: Res, var s: Res, t: Res): show(s)`: `r` is never used and
-- dies on entry; `t` is borrowed and never dropped. `s`, a parameter, dies
-- once `show` returns, before the temporaries it borrows (#407).
#guard body [showS (v "s")] [⟨.owned, "r", res⟩, ⟨.owned, "s", res⟩, ⟨.read, "t", res⟩] ==
  [.drop (v "r"), showD (v "s")]

-- `return a.id`: no drop is inserted, since returning destroys what remains.
#guard body [newRes "a" 1, .ret (some (.place (fld "a" "id")))] ==
  [newRes "a" 1, .ret (some (.place (fld "a" "id")))]

/-- `struct Pair: var a: Res; var b: Res; var n: Int` with the destructor
body `deinit`. -/
private def pair (deinit : List Stmt) : StructDecl :=
  ⟨"Pair", [("a", res), ("b", res), ("n", .int)], .none, true, none, some deinit, [], [], false, [], false, [], false, [], []⟩

private def deinitOf (sd : StructDecl) : Option (List Stmt) := (elabStruct { structs := [sd], funs := [] } sd).deinit

-- `__deinit__`: `print(self.b.id)`. `self.a` is never used and is destroyed
-- before the body; `self.b` after its last use. `self.n`, a number, ends as `self.a` does.
#guard deinitOf (pair [.print [.place (.field (fld "self" "b") "id")]]) ==
  some [.drop (fld "self" "a"), .drop (fld "self" "n"), .print [.place (.field (fld "self" "b") "id")],
    .drop (fld "self" "b")]

-- `__deinit__`: `show(self.a); print("mid"); show(self.b)`: each field dies
-- after its own last use, not all at the end, once the call is done, as a
-- parameter does (#407).
#guard deinitOf (pair [showS (fld "self" "a"), say "mid", showS (fld "self" "b")]) ==
  some [.drop (fld "self" "n"), showD (fld "self" "a"), say "mid", showD (fld "self" "b")]

-- `__deinit__`: `consume(self.a^)`: a field moved away is not destroyed.
#guard deinitOf (pair [.expr (.call "consume" [.transfer (fld "self" "a")])]) ==
  some [.drop (fld "self" "b"), .drop (fld "self" "n"),
    .expr (.call "consume" [.transfer (fld "self" "a")])]

-- `var a = Res(1); print("mid"); ref r = a; print("end")`: an unused
-- `ref` binding locates `a` without using it, so `a` dies at its previous
-- last use, its declaration (#523).
#guard body [newRes "a" 1, say "mid", .refDecl "r" (.place (v "a")), say "end"] ==
  [newRes "a" 1, .drop (v "a"), say "mid", .refDecl "r" (.place (v "a")), say "end"]

-- A reference used later still keeps its referent alive to that use.
#guard body [newRes "a" 1, say "mid", .refDecl "r" (.place (v "a")), showS (v "r"), say "end"] ==
  [newRes "a" 1, say "mid", .refDecl "r" (.place (v "a")), showS (v "r"), .drop (v "a"), say "end"]

-- Binding a reference to another unused reference uses neither, so the
-- value dies at its previous last use (#523).
#guard body [newRes "a" 1, say "mid", .refDecl "r" (.place (v "a")),
    .refDecl "s" (.place (v "r")), say "end"] ==
  [newRes "a" 1, .drop (v "a"), say "mid", .refDecl "r" (.place (v "a")),
    .refDecl "s" (.place (v "r")), say "end"]

-- A field of a local struct is a place that the binding only locates, so
-- the struct dies at its previous last use (#523).
#guard body [newRes "a" 1, say "mid", .refDecl "r" (.place (fld "a" "id")), say "end"] ==
  [newRes "a" 1, .drop (v "a"), say "mid", .refDecl "r" (.place (fld "a" "id")), say "end"]

-- A place reached through `p^.f` is read by the binding, so `p` lives
-- until the binding even when the reference is unused (#523).
#guard
  let p : Stmt := .decl "p" (.struct "Pair")
    (some (.call "Pair" [.call "Res" [.int 1], .call "Res" [.int 2], .int 7]))
  body [p, say "mid", .refDecl "r" (.place (.field (.transferred (v "p")) "a")), say "end"] ==
    [p, say "mid", .refDecl "r" (.place (.field (.transferred (v "p")) "a")), .drop (v "p"),
      say "end"]

-- The subscript of a list is read while the binding locates its element,
-- so the list lives until the binding even when the reference is unused.
#guard
  let xs : Stmt := .decl "xs" (.list res) (some (.list res [.call "Res" [.int 9]]))
  body [xs, say "mid", .refDecl "r" (.place (.index (v "xs") (.int 0))), say "end"] ==
    [xs, say "mid", .refDecl "r" (.place (.index (v "xs") (.int 0))), .drop (v "xs"), say "end"]

-- A value last used in a read place's index dies at the index (#377).
#guard
  let xs : Stmt := .decl "xs" (.list .int) (some (.list .int [.int 10, .int 20]))
  body [newRes "a" 1, xs,
    .print [.place (.index (v "xs") (.call "pz" [.place (v "a")]))], say "end"] ==
  [newRes "a" 1, xs,
    .print [.place (.index (v "xs")
      (.withDrops (.call "pz" [.place (v "a")]) [] [] [v "a"]))], .drop (v "xs"), say "end"]

-- A bare place whose last use is a read place's index dies there (#377).
#guard
  let xs : Stmt := .decl "xs" (.list .int) (some (.list .int [.int 10, .int 20]))
  body [newRes "a" 1, xs,
    .print [.place (.index (v "xs") (.place (fld "a" "id")))], say "end"] ==
  [newRes "a" 1, xs,
    .print [.place (.index (v "xs") (.withDrops (.place (fld "a" "id")) [] [v "a"] []))],
    .drop (v "xs"), say "end"]

-- Nested indices elaborate the inner one first (#377). The list `ys` dies
-- once its element is read, before `xs` is (#1592).
#guard
  let xs : Stmt := .decl "xs" (.list .int) (some (.list .int [.int 10, .int 20]))
  let ys : Stmt := .decl "ys" (.list .int) (some (.list .int [.int 1, .int 0]))
  body [newRes "a" 1, xs, ys,
    .print [.place (.index (v "xs") (.place (.index (v "ys") (.call "pz" [.place (v "a")]))))],
    say "end"] ==
  [newRes "a" 1, xs, ys,
    .print [.place (.index (v "xs") (.withDrops (.place (.index (v "ys")
      (.withDrops (.call "pz" [.place (v "a")]) [] [] [v "a"]))) [] [v "ys"] []))],
    .drop (v "xs"), say "end"]

-- A `var` parameter that only an unused binding names dies before the body
-- runs, as one the body never uses does (#523).
#guard body [say "in", .refDecl "r" (.place (v "p")), say "after"] [⟨.owned, "p", res⟩] ==
  [.drop (v "p"), say "in", .refDecl "r" (.place (v "p")), say "after"]

-- In `__deinit__`, a field that only an unused binding names dies before
-- the body runs, like every unused field (#523).
#guard deinitOf (pair [say "in", .refDecl "r" (.place (fld "self" "a")), say "after"]) ==
  some [.drop (fld "self" "a"), .drop (fld "self" "b"), .drop (fld "self" "n"), say "in",
    .refDecl "r" (.place (fld "self" "a")), say "after"]

/-- `cfirst`, `cthree` and the readers the guards below call: a function
that returns a reference into the first of two `var` parameters, one into
the first two of three, and two that read a `Res`. -/
private def cfirst : FunDecl :=
  ⟨"cfirst", [⟨.ref, "a", res⟩, ⟨.ref, "b", res⟩], res, [], some ["a"], false⟩
private def cthree : FunDecl :=
  ⟨"cthree", [⟨.ref, "a", res⟩, ⟨.ref, "b", res⟩, ⟨.ref, "c", res⟩], res, [],
    some ["a", "b"], false⟩
private def see : FunDecl := ⟨"see", [⟨.read, "a", res⟩], .int, [], none, false⟩
private def see2 : FunDecl := ⟨"see2", [⟨.read, "a", res⟩, ⟨.read, "b", res⟩], .int, [], none, false⟩

/-- A function body, elaborated with the `var` parameters `params` beside
`cfirst`, `cthree`, `see` and `see2`. -/
private def firstBody (b : List Stmt) (params : List Param) : List Stmt :=
  (elabFun { structs := [], funs := [cfirst, cthree, see, see2] }
    ⟨"f", params, .noneType, b, none, false⟩).body

-- A `var` that copies a value from a reference a call returns keeps the
-- parameter it points into until the copy: `p` dies after it (#422), and `l`,
-- the local variable the call last uses, before it (#1594).
#guard firstBody
    [newRes "l" 7, .decl "y" res (some (.call "cfirst" [.place (v "p"), .place (v "l")])),
      .expr (.call "see" [.place (v "y")])]
    [⟨.owned, "p", res⟩] ==
  [newRes "l" 7,
    .decl "y" res (some (.withDrops (.call "cfirst" [.place (v "p"), .place (v "l")]) [] [] [v "l"])),
    .drop (v "p"), .expr (.call "see" [.place (v "y")]), .drop (v "y")]

-- The assignment form behaves the same, and the value it replaces dies
-- right after its declaration (#191, #422).
#guard firstBody
    [newRes "l" 7, newRes "y" 3,
      .assign (v "y") (.call "cfirst" [.place (v "p"), .place (v "l")]),
      .expr (.call "see" [.place (v "y")])]
    [⟨.owned, "p", res⟩] ==
  [newRes "l" 7, newRes "y" 3, .drop (v "y"),
    .assign (v "y") (.withDrops (.call "cfirst" [.place (v "p"), .place (v "l")]) [] [] [v "l"]),
    .drop (v "p"), .expr (.call "see" [.place (v "y")]), .drop (v "y")]

-- A `ref` binding only locates the reference, so the slots die in the
-- order of the owned slots, the parameter first (#523).
#guard firstBody
    [newRes "l" 7, .refDecl "r" (.call "cfirst" [.place (v "p"), .place (v "l")]), .pass]
    [⟨.owned, "p", res⟩] ==
  [newRes "l" 7, .refDecl "r" (.call "cfirst" [.place (v "p"), .place (v "l")]),
    .drop (v "p"), .drop (v "l"), .pass]

-- A local variable a returned reference may point into dies after the copy
-- too, and after the parameter (#422).
#guard firstBody
    [newRes "l" 7, newRes "x" 8,
      .decl "y" res (some (.call "cthree" [.place (v "p"), .place (v "x"), .place (v "l")])),
      .expr (.call "see" [.place (v "y")])]
    [⟨.owned, "p", res⟩] ==
  [newRes "l" 7, newRes "x" 8,
    .decl "y" res (some (.withDrops
      (.call "cthree" [.place (v "p"), .place (v "x"), .place (v "l")]) [] [] [v "l"])),
    .drop (v "p"), .drop (v "x"), .expr (.call "see" [.place (v "y")]),
    .drop (v "y")]

-- Erasing the drops of an elaborated body gives the body back.
#guard
  let b := [newRes "a" 1, .ifElse (.bool true) [consumeS "a"] [say "no"]]
  stripBlock (body b) == b

end MojoGrimoireTest.Elab
