import MojoGrimoire.Check.Elaboration
import MojoGrimoire.Parse.Infer

/-!
A reference bound with `ref`, or returned, to a call with releases around it
(#38). When a value dies at a call that returns a reference, elaboration wraps
the call in `withDrops`, and the recheck of the elaboration
(`checkElaborated`) must see through the wrapper as the source check sees the
call. Each program here runs on the pinned nightly,
which prints 2, or 3 for the operators (`summed`).

The value dies in one of three ways. An argument passed `var`, and a
`TrivialRegisterPassable` argument passed `read`, which is a copy (#566),
die once the arguments are loaded, before the call (`pre`). An
`ImplicitlyCopyable` argument passed `read` is borrowed: a local variable
dies once the call is done (`post`), and an owned parameter then too,
before the call's borrowed temporaries (`early`). At the top of a `ref`
binding, such a local dies after the statement, with no wrapper.
-/

namespace MojoGrimoireTest.Check.RefTargetDrops

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Elab MojoGrimoire.Parse

/-- Whether `e` is a call or a method call with releases around it, at any
depth of wrappers, one of them with a release. -/
private def wrapped : Expr → Bool
  | .withDrops c pre early post =>
    callForm c && (!(pre ++ early ++ post).isEmpty || wrapped c)
  | _ => false

/-- Whether the statement `s` binds or returns such a call. -/
private def bindsWrapped : Stmt → Bool
  | .refDecl _ e | .ret (some e) => wrapped e
  | _ => false

/-- The source passes `checkSource`, the body of `f` in its elaboration,
as `checkElaborated` reads it (`unmoveProgram`), satisfies `shape`, and the elaboration passes `checkElaborated`. -/
private def rechecksWith (f : Name) (shape : List Stmt → Bool) (src : String) : Bool :=
  match parse src with
  | .error _ => false
  | .ok p => match SourceProgram.ofCore? p with
    | none => false
    | some s => (checkSource s).toOption.any fun ir =>
      ((unmoveProgram ir.core).funs.find? (·.name == f)).any (fun fd => shape fd.body) && (checkElaborated ir).isOk

/-- `rechecksWith`, where the body of `f` binds or returns a wrapped call
(`wrapped`) when `wraps` holds, and otherwise does not. -/
private def rechecks (f : Name) (wraps : Bool) : String → Bool :=
  rechecksWith f fun body => body.any bindsWrapped == wraps

/-- A struct of the trait `trait` and two functions that return a reference
to their second argument, a free one and a method, whose first argument is
passed with the convention `conv`. -/
private def header (trait conv : String) : String :=
  s!"@fieldwise_init\nstruct Q({trait}):\n    var x: Int\n" ++
  s!"    def mpick({conv}self, ref b: Q) -> ref[b] Q:\n        return b\n\n" ++
  s!"def pick({conv}a: Q, ref b: Q) -> ref[b] Q:\n    return b\n\n"

/-- `ref e = c` in `main`, with `a` a local variable. -/
private def inMain (c : String) : String :=
  s!"def main():\n    var a = Q(1)\n    var b = Q(2)\n    ref e = {c}\n    print(e.x)\n"

/-- `return c` in a function returning a reference, with `a` a local variable. -/
private def returned (c : String) : String :=
  s!"def g(ref b: Q) -> ref[b] Q:\n    var a = Q(1)\n    return {c}\n\n" ++
  "def main():\n    var b = Q(2)\n    ref e = g(b)\n    print(e.x)\n"

/-- `ref e = c` with `a` an owned parameter. -/
private def owned (c : String) : String :=
  s!"def h(var a: Q, ref b: Q):\n    ref e = {c}\n    print(e.x)\n\n" ++
  "def main():\n    var b = Q(2)\n    h(Q(1), b)\n"

private def ic : String := "ImplicitlyCopyable"
private def trp : String := "TrivialRegisterPassable"

-- An argument passed `var` dies before the call (`pre`).
#guard rechecks "main" true (header ic "var " ++ inMain "pick(a, b)")
#guard rechecks "main" true (header ic "var " ++ inMain "a.mpick(b)")
#guard rechecks "main" true (header trp "var " ++ inMain "pick(a, b)")
#guard rechecks "main" true (header trp "var " ++ inMain "a.mpick(b)")
#guard rechecks "g" true (header ic "var " ++ returned "pick(a, b)")
#guard rechecks "g" true (header ic "var " ++ returned "a.mpick(b)")
#guard rechecks "g" true (header trp "var " ++ returned "pick(a, b)")
#guard rechecks "g" true (header trp "var " ++ returned "a.mpick(b)")
#guard rechecks "h" true (header ic "var " ++ owned "pick(a, b)")
#guard rechecks "h" true (header ic "var " ++ owned "a.mpick(b)")
#guard rechecks "h" true (header trp "var " ++ owned "pick(a, b)")
#guard rechecks "h" true (header trp "var " ++ owned "a.mpick(b)")

-- A register-passable argument passed `read` is a copy, and its variable
-- dies before the call (`pre`).
#guard rechecks "main" true (header trp "" ++ inMain "pick(a, b)")
#guard rechecks "main" true (header trp "" ++ inMain "a.mpick(b)")
#guard rechecks "g" true (header trp "" ++ returned "pick(a, b)")
#guard rechecks "g" true (header trp "" ++ returned "a.mpick(b)")
#guard rechecks "h" true (header trp "" ++ owned "pick(a, b)")
#guard rechecks "h" true (header trp "" ++ owned "a.mpick(b)")

-- A borrowed local dies once a returned call is done (`post`), and a
-- borrowed owned parameter then too (`early`).
#guard rechecks "g" true (header ic "" ++ returned "pick(a, b)")
#guard rechecks "g" true (header ic "" ++ returned "a.mpick(b)")
#guard rechecks "h" true (header ic "" ++ owned "pick(a, b)")
#guard rechecks "h" true (header ic "" ++ owned "a.mpick(b)")

-- A borrowed local at the top of a binding dies after it, with no wrapper.
#guard rechecks "main" false (header ic "" ++ inMain "pick(a, b)")
#guard rechecks "main" false (header ic "" ++ inMain "a.mpick(b)")

/-- A value returned from a call that returns a reference into a local
variable: the local dies once the call is read, outside a second wrapper
around the call, so that it is not read again as a borrowed argument after
it dies (`checkPreCall` sees only the outermost operation). -/
private def valueReturn (conv : String) : String :=
  header ic conv ++ "def g(var a: Q) -> Q:\n    var b = Q(2)\n    return pick(a, b)\n\n" ++
  "def main():\n    var q = g(Q(1))\n    print(q.x)\n"

/-- `rechecksWith`, where `g` returns its call of `pick` inside three
wrappers, the outermost with a release. -/
private def valueRechecks : String → Bool :=
  rechecksWith "g" fun body => body.any fun
    | .ret (some (.withDrops (.withDrops (.withDrops (.call "pick" _) ..) [] [] []) (_ :: _) [] [])) => true
    | _ => false

#guard valueRechecks (valueReturn "var ")
#guard valueRechecks (valueReturn "")

/-- An operand of an operator that is a call returning a reference to an
`Int`, at which a value dies: wrapped, it is checked as a value, the copy
of the `Int` required inside the call rather than after the operation.
Each prints 3. -/
private def summed (trait conv line : String) : String :=
  header trait conv ++ s!"def pk({conv}a: Q, ref n: Int) -> ref[n] Int:\n    return n\n\n" ++
  s!"def main():\n    var a = Q(1)\n    var n = 2\n{line}"

/-- `rechecksWith`, where `main` holds an operator whose right operand is
a wrapped call. The operator is wrapped too, since `n` dies at it. -/
private def sumRechecks : String → Bool :=
  rechecksWith "main" fun body => body.any fun
    | .print [.withDrops (.binary _ _ b) ..] | .decl _ _ (some (.withDrops (.binary _ _ b) ..)) => wrapped b
    | _ => false

#guard sumRechecks (summed ic "var " "    print(1 + pk(a, n))\n")
#guard sumRechecks (summed ic "" "    var m = 1 + pk(a, n)\n    print(m)\n")
#guard sumRechecks (summed trp "" "    print(1 + pk(a, n))\n")

/-- The rejection of a `ref` binding to `e` in `main`, given the function
`one`, which returns no reference, and the variable `a`. -/
private def bindError (e : Expr) : Option CheckError :=
  let one : FunDecl := ⟨"one", [⟨.read, "a", .int⟩], .int, [.ret (some (.place (.var "a")))], none, false⟩
  let main : FunDecl := ⟨"main", [], .noneType, [.decl "a" .int (some (.int 1)), .refDecl "e" e], none, false⟩
  match checkProgram { structs := [], funs := [one, main] } with
  | .ok () => none
  | .error r => some r.error

-- A wrapped call that returns no reference, and a wrapped place, are
-- values, as they are unwrapped: an `Int` value has no memory origin
-- (`registerValue`, #1594).
#guard bindError (.call "one" [.place (.var "a")]) == some (.escapingReference "main")
#guard bindError (.withDrops (.call "one" [.place (.var "a")]) [] [] [.var "a"]) ==
  some (.escapingReference "main")
#guard bindError (.withDrops (.withDrops (.call "one" [.place (.var "a")]) [] [] []) [.var "a"] [] []) ==
  some (.escapingReference "main")
#guard bindError (.withDrops (.place (.var "a")) [] [] []) == some (.escapingReference "main")
#guard bindError (.place (.var "a")) == none

end MojoGrimoireTest.Check.RefTargetDrops
