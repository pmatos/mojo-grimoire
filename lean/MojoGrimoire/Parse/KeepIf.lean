import MojoGrimoire.Core.Moves
import MojoGrimoire.Parse.Generics

/-!
`d.keep_if(f)` (#1770): the pairs of the dictionary `d` for which the function
`f` gives false are removed.

`f` may refer to variables around it, which only compile-time code can follow
(#937). So before that code runs, the call becomes the loop that it stands for,
which calls `f` itself: it visits the pairs in the order in which they were
added, passes the key and the value in the dictionary, and removes a pair at
once. Then the dictionary packs its order (`MojoGrimoire.Core.HashTable.packed`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The loop that `p.keep_if(f)` stands for, with the variables of the number `n`. -/
def keepLoop (n : Nat) (p : Place) (f : Expr) : List Stmt :=
  let (i, kept) : Name × Name := (s!"$pair{n}", s!"$kept{n}")
  let at_ : Expr := .place (.var i)
  let pair := Place.index (.field p "$entries") (.method p "$at" [at_])
  let args := [Expr.place (.field pair "key"), .place (.field pair "value")]
  let test : Expr := match f with
    | .place (.var g) => .call g args
    | f => .callValue .unknown f args
  [.decl i .int (some (.int 0)),
   .whileLoop (.binary .lt at_ (.method p "$size" []))
    [.decl kept .bool (some test),
     .ifElse (.place (.var kept)) [.assign (.var i) (.binary .add at_ (.int 1))] [.expr (.method p "$remove" [at_])]],
   .expr (.method p "$pack" [])]

mutual
/-- The statement `s` with each call of `keep_if` as its loop (`keepLoop`), from
the number `n` on, and the next number. -/
def Stmt.keepingPairs (n : Nat) : Stmt → List Stmt × Nat
  | .expr (.method p "keep_if" [f]) => if p.isPath then (keepLoop n p f, n + 1) else ([.expr (.method p "keep_if" [f])], n)
  | .ifElse c a b =>
    let (a, n) := blockKeepingPairs n a
    let (b, n) := blockKeepingPairs n b
    ([.ifElse c a b], n)
  | .whileLoop c body =>
    let (body, n) := blockKeepingPairs n body
    ([.whileLoop c body], n)
  | s => ([s], n)

/-- The statements of a block, each as `Stmt.keepingPairs` gives it. -/
def blockKeepingPairs (n : Nat) : List Stmt → List Stmt × Nat
  | [] => ([], n)
  | s :: ss =>
    let (s, n) := Stmt.keepingPairs n s
    let (ss, n) := blockKeepingPairs n ss
    (s ++ ss, n)
end

/-- The program `prog` with the calls of `keep_if` as their loops, unless a type of
its own has a method of that name. -/
def withKeepIf (prog : Program) : Program :=
  if prog.structs.any fun sd => sd.methods.any (·.name == "keep_if") then prog else
  mapFuns prog fun fd => { fd with body := (blockKeepingPairs 0 fd.body).1 }

end MojoGrimoire.Parse
