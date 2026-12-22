import MojoGrimoire.Check.Instantiate

/-!
Tests of where the type phase reports two methods of one struct with an
identical signature (#360): with the struct's members, before them, after
every free function's body and every struct's own declaration, and in the
order of the declarations. Each program is written in Mojo in its comment.
-/

namespace MojoGrimoireTest.Check.DuplicateOrder

open MojoGrimoire.Core MojoGrimoire.Check

/-- `def m(self): pass` of the struct `s`. -/
private def selfM (s : Name) : FunDecl :=
  ⟨"m", [⟨.read, "self", .struct s⟩], .noneType, [], none, false⟩

/-- `struct s: def m(self): pass; def m(self): pass` -/
private def dupM (s : Name) : StructDecl :=
  ⟨s, [], .none, false, none, none, [selfM s, selfM s], [], false, [], false, [], false, [], []⟩

/-- `struct s: def m(self): pass; def m(self): pass; def n(self): var b: Bool = 5; print(b)` -/
private def dupAndBad (s : Name) : StructDecl :=
  { dupM s with methods := [selfM s, selfM s,
    ⟨"n", [⟨.read, "self", .struct s⟩], .noneType,
      [.decl "b" .bool (some (.int 5)), .print [.place (.var "b")]], none, false⟩] }

/-- `struct s: var id: Int`, which its values cannot be copied out of. -/
private def movable (s : Name) : StructDecl :=
  ⟨s, [("id", .int)], .none, false, none, none, [], [], false, [], false, [], false, [], []⟩

/-- `struct ZzBad(Copyable): var r: ZzRes`. -/
private def copyableBad : StructDecl :=
  ⟨"ZzBad", [("r", .struct "ZzRes")], .explicit, false, none, none, [], [], false, [], false, [], false, [], []⟩

/-- `struct s: def n(self): var b: Bool = 5; print(b)`. -/
private def badMethod (s : Name) : StructDecl :=
  ⟨s, [], .none, false, none, none,
    [⟨"n", [⟨.read, "self", .struct s⟩], .noneType,
      [.decl "b" .bool (some (.int 5)), .print [.place (.var "b")]], none, false⟩], [], false, [], false, [], false, [], []⟩

/-- `struct s: var m: Int; def m(self): pass`. -/
private def fieldMethod (s : Name) : StructDecl :=
  ⟨s, [("m", .int)], .none, false, none, none, [selfM s], [], false, [], false, [], false, [], []⟩

/-- `struct s: var p: s`. -/
private def valueCycle (s : Name) : StructDecl :=
  ⟨s, [("p", .struct s)], .none, false, none, none, [], [], false, [], false, [], false, [], []⟩

/-- `struct s: var halves: Array[s, 2]`. -/
private def arrayCycle (s : Name) : StructDecl :=
  ⟨s, [("halves", .array (.struct s) 2)], .none, false, none, none, [], [], false, [], false, [], false, [], []⟩

/-- `def f(): var b: Bool = 5; print(b)`. -/
private def badBoolFun : FunDecl :=
  ⟨"f", [], .noneType,
    [.decl "b" .bool (some (.int 5)), .print [.place (.var "b")]], none, false⟩

/-- A program of the structs `ss` and the functions `fs`, with a `main`. -/
private def program (ss : List StructDecl) (fs : List FunDecl) : Program :=
  { structs := ss, funs := fs ++ [⟨"main", [], .noneType, [.print [.int 1]], none, false⟩] }

/-- The class of error a program is rejected with, or `none` if it is
accepted. -/
private def verdict (p : Program) : Option CheckError :=
  match checkProgram p with
  | .ok () => none
  | .error r => some r.error

private def dup : Option CheckError := some (.duplicate "m")
private def typeErr : Option CheckError := some (.typeMismatch .bool .int)
private def uncopyable : Option CheckError := some (.uncopyableField "ZzBad" "r" (.struct "ZzRes"))

-- A free function's body comes before the duplicate, though it is declared
-- after the struct.
#guard verdict (program [dupM "B"] [badBoolFun]) == typeErr
-- An earlier struct's copy initializer comes first; a later one comes after.
#guard verdict (program [dupM "B", movable "ZzRes", copyableBad] []) == dup
#guard verdict (program [movable "ZzRes", copyableBad, dupM "B"] []) == uncopyable
-- An earlier struct's member comes first; a later one comes after.
#guard verdict (program [badMethod "A", dupM "B"] []) == typeErr
#guard verdict (program [dupM "B", badMethod "A"] []) == dup
-- The struct's own members, and a cycle of its own fields, come after.
#guard verdict (program [dupAndBad "B"] []) == dup
#guard verdict (program [{ dupM "B" with fields := [("p", .struct "B")] }] []) == dup
-- A later struct's cycle, by value or of arrays, comes after.
#guard verdict (program [dupM "B", valueCycle "Loop"] []) == dup
#guard verdict (program [dupM "B", arrayCycle "Twin"] []) == dup
-- A field and a method of one name are reported at the struct's own
-- declaration, before a cycle of arrays.
#guard verdict (program [fieldMethod "B", arrayCycle "Twin"] []) == dup
-- A struct resolved from an earlier array field still reports the duplicate
-- at its own place, after a free function's body.
#guard verdict (program [⟨"A", [("bs", .array (.struct "B") 1)], .none, false, none, none,
  [], [], false, [], false, [], false, [], []⟩, dupM "B"] [badBoolFun]) == typeErr

-- Within a struct the compiler checks the declarations of one name
-- together, in the order the names first appear: an earlier declaration of
-- the name has its body checked first, and the names that follow wait.
private def badBody : List Stmt :=
  [.decl "b" .bool (some (.int 5)), .print [.place (.var "b")]]

private def firstBad : StructDecl :=
  ⟨"B", [], .none, false, none, none,
    [⟨"m", [⟨.read, "self", .struct "B"⟩], .noneType, badBody, none, false⟩, selfM "B"], [], false, [], false, [], false, [], []⟩

private def badBetween : StructDecl :=
  ⟨"B", [], .none, false, none, none,
    [selfM "B",
     ⟨"n", [⟨.read, "self", .struct "B"⟩], .noneType, badBody, none, false⟩, selfM "B"], [], false, [], false, [], false, [], []⟩

private def initBad : StructDecl :=
  { dupM "B" with init := some ⟨"__init__", [⟨.out, "self", .struct "B"⟩], .noneType,
      badBody, none, false⟩ }

private def deinitBad : StructDecl :=
  { dupM "B" with deinit := some badBody }

/-- A program of the struct `sd` whose members are visited in the order
`ms`, with a `main`. -/
private def ordered (sd : StructDecl) (ms : List Member) : Program :=
  { structs := [sd],
    funs := [⟨"main", [], .noneType, [.print [.int 1]], none, false⟩],
    order := [.struct 0 ms, .func 0] }

-- The first `m` has a body error, before the second `m` redefines it.
#guard verdict (program [firstBad] []) == typeErr
-- A method declared between two `m`s waits for the redefinition.
#guard verdict (program [badBetween] []) == dup
-- An initializer's body comes before the redefinition when it is declared
-- first, and after it when declared between the `m`s.
#guard verdict (ordered initBad [.init, .method 0, .method 1]) == typeErr
#guard verdict (ordered initBad [.method 0, .init, .method 1]) == dup
-- The destructor's body likewise.
#guard verdict (ordered deinitBad [.deinit, .method 0, .method 1]) == typeErr
#guard verdict (ordered deinitBad [.method 0, .deinit, .method 1]) == dup

end MojoGrimoireTest.Check.DuplicateOrder
