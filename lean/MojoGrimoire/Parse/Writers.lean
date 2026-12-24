import MojoGrimoire.Check.Printable
import MojoGrimoire.Parse.CaseMethods

/-!
The writers of the structs that declare `Writable` (#1333).

`print(x)` and `String(x)` write a value of such a struct as its own
`write_to` appends text to a `Writer`, a `String` here, when the struct
declares one that fits `Writable`'s (`MojoGrimoire.Check.writesItself`).
Otherwise they write it as `Writable`'s default does: the struct's name,
then, in parentheses and separated by `, `, each field as its name, `=` and
what the field's value writes, a String without quotes and a struct as it
writes itself; a type with cases, its name, the case and what that holds. So `S(1, True, "x", In(2))` writes `S(a=1, b=True, s=x,
i=In(n=2))`.

Such a struct with no `write_to` of its own has the default as its
`write_to`, which a call may name too. Each such struct also gets a method
that `print` and `String` call (`MojoGrimoire.Check.writeMethod`),
`def $write_to(self, mut w: String)`: it calls `write_to` when that fits,
and otherwise writes the default. A struct none of whose values can be
written gets neither. Both come after the struct's own members, which the
text of the program orders, so neither is part of its text.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The arguments of the `w.write(…)` of `Writable`'s default for the
struct `sd`: its name (`Program.shownName`) and `(`, each field's name with `=` and the field
itself, separated by `, `, and `)`. -/
def defaultParts (prog : Program) (sd : StructDecl) : List Expr :=
  let field (i : Nat) (f : Name) : List Expr :=
    [.str ((if i == 0 then "" else ", ") ++ f ++ "="), .place (.field (.var "self") f)]
  .str (prog.shownName sd.name ++ "(") :: (sd.fields.zipIdx.flatMap fun ((f, _), i) => field i f) ++ [.str ")"]

/-- A method of the struct `s` that writes to `w`, a mutable `String`,
with the body `body`. -/
def writerDecl (s m : Name) (body : List Stmt) : FunDecl :=
  ⟨m, [⟨.read, "self", .struct s⟩, ⟨.mutable, "w", .string⟩], .noneType, body, none, false⟩

/-- The struct `sd` with its writers, if it declares `Writable` and its
values can be written (`printable`): `Writable`'s default as its
`write_to` when it has none, and the method that `print` calls
(`writeMethod`), a call of `write_to` when that fits (`writesItself`) and
the default otherwise (`defaultParts`). -/
def withWriters (prog : Program) (sd : StructDecl) : StructDecl :=
  if sd.trait || sd.archetype || !conformsTo prog (.struct sd.name) "Writable" ||
      !printable prog (.struct sd.name) then sd
  else
    let default := match prog.cases.find? (·.name == sd.name) with
      | some t => caseWriter prog t sd
      | none => [Stmt.expr (.method (.var "w") "write" (defaultParts prog sd))]
    let own := if sd.methods.any (·.name == "write_to") then []
      else [writerDecl sd.name "write_to" default]
    let sd' := { sd with methods := sd.methods ++ own }
    let body := if writesItself sd' then [Stmt.expr (.method (.var "self") "write_to" [.place (.var "w")])]
      else default
    { sd' with methods := sd'.methods ++ [writerDecl sd.name writeMethod body] }

end MojoGrimoire.Parse
