import MojoGrimoire.Check.Elaboration
import MojoGrimoire.Parse.Infer

/-!
A reference bound with `ref`, or returned, to a call with releases around it
(#38). When a value dies at a call that returns a reference, elaboration
wraps the call in `withDrops`, and the recheck of the elaboration
(`checkElaborated`) must see through the wrapper as the source check sees
the call. Each program here runs at the pinned compiler
(nightly 1.3.0.dev2026111905), which prints 2, or 3 for the operators
(`summed`).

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

/-- The source passes `checkSource`, and its elaboration passes
`checkElaborated`; when `wraps` holds, the body of `f` in the elaboration
binds or returns a wrapped call (`wrapped`), and otherwise it does not. -/
private def rechecks (f : Name) (wraps : Bool) (src : String) : Bool :=
  match parse src with
  | .error _ => false
  | .ok p => match SourceProgram.ofCore? p with
    | none => false
    | some s => (checkSource s).toOption.any fun ir =>
      (ir.core.funs.find? (·.name == f)).any (fun fd => fd.body.any bindsWrapped == wraps) &&
      (checkElaborated ir).isOk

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

/-- The source passes `checkSource`, `g` returns its call of `pick` inside
three wrappers, the outermost with a release, and the elaboration passes
`checkElaborated`. -/
private def valueRechecks (src : String) : Bool :=
  match parse src with
  | .error _ => false
  | .ok p => match SourceProgram.ofCore? p with
    | none => false
    | some s => (checkSource s).toOption.any fun ir =>
      (ir.core.funs.find? (·.name == "g")).any (fun fd => fd.body.any fun
        | .ret (some (.withDrops (.withDrops (.withDrops (.call "pick" _) ..) [] [] []) (_ :: _) [] [])) => true
        | _ => false) &&
      (checkElaborated ir).isOk

#guard valueRechecks (valueReturn "var ")
#guard valueRechecks (valueReturn "")

/-- An operand of an operator that is a call returning a reference to an
`Int`, at which a value dies: wrapped, it is checked as a value, the copy
of the `Int` required inside the call rather than after the operation.
Each prints 3. -/
private def summed (trait conv line : String) : String :=
  header trait conv ++ s!"def pk({conv}a: Q, ref n: Int) -> ref[n] Int:\n    return n\n\n" ++
  s!"def main():\n    var a = Q(1)\n    var n = 2\n{line}"

/-- The source passes `checkSource`, `main` holds an operator whose right
operand is a wrapped call, and the elaboration passes `checkElaborated`. -/
private def sumRechecks (src : String) : Bool :=
  match parse src with
  | .error _ => false
  | .ok p => match SourceProgram.ofCore? p with
    | none => false
    | some s => (checkSource s).toOption.any fun ir =>
      (ir.core.funs.find? (·.name == "main")).any (fun fd => fd.body.any fun
        | .print [.binary _ _ b] | .decl _ _ (some (.binary _ _ b)) => wrapped b
        | _ => false) &&
      (checkElaborated ir).isOk

#guard sumRechecks (summed ic "var " "    print(1 + pk(a, n))\n")
#guard sumRechecks (summed ic "" "    var m = 1 + pk(a, n)\n    print(m)\n")
#guard sumRechecks (summed trp "" "    print(1 + pk(a, n))\n")

/-- The rejection of a `ref` binding to `e` in `main`, given the function
`one`, which returns no reference, and the variable `a`. -/
private def bindError (e : Expr) : Option CheckError :=
  let one : FunDecl := ⟨"one", [⟨.read, "a", .int⟩], .int, [.ret (some (.place (.var "a")))], none⟩
  let main : FunDecl := ⟨"main", [], .noneType, [.decl "a" .int (some (.int 1)), .refDecl "e" e], none⟩
  match checkProgram { structs := [], funs := [one, main] } with
  | .ok () => none
  | .error r => some r.error

-- A wrapped call that returns no reference, and a wrapped place, are no
-- references, as they are unwrapped.
#guard bindError (.call "one" [.place (.var "a")]) == some .notAReference
#guard bindError (.withDrops (.call "one" [.place (.var "a")]) [] [] [.var "a"]) == some .notAReference
#guard bindError (.withDrops (.withDrops (.call "one" [.place (.var "a")]) [] [] []) [.var "a"] [] []) ==
  some .notAReference
#guard bindError (.withDrops (.place (.var "a")) [] [] []) == some .notAReference
#guard bindError (.place (.var "a")) == none

end MojoGrimoireTest.Check.RefTargetDrops
