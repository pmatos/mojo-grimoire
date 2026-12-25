import MojoGrimoire.Check.Overloads
import MojoGrimoire.Check.Printable
import MojoGrimoire.Parse.CaseMethods
import MojoGrimoire.Print.Type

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
`def $write_to(self, mut writer: String)`: it calls the `write_to` that fits,
or else the default. A `write_to` that does not fit leaves the default beside it,
as one more overload (`withDefault`). Both come after the struct's own members, which the
text of the program orders, so neither is part of its text.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The statements by which `Writable`'s default writes the struct `sd`: its
name (`Program.shownName`) and `(`, each field's name, `=` and the field
itself, separated by `, `, and `)`. In place of a field that cannot be written
stands what shows that (`lacking`). -/
def defaultBody (prog : Program) (sd : StructDecl) : List Stmt :=
  let field (i : Nat) (f : Name) (t : Ty) : List Stmt :=
    writeParts ((if i == 0 then [] else [.str ", "]) ++ [.str (Name.shown f), .str "="]) ++
      if t == .noneType then writeParts [.str "None"]
      else if printable prog t then writeParts [.place (.field (.var "self") f)] else [.expr (.call (lacking "Writable") [])]
  writeParts [.str (prog.shownName sd.name), .str "("] ++ (sd.fields.zipIdx.flatMap fun ((f, t), i) => field i f t) ++
    writeParts [.str ")"]

/-- A method of a struct, whose `self` has the type `self` (`ownType`), that writes to
`writer`, one of any type, with the body `body`. -/
def writerDecl (self : Ty) (m : Name) (body : List Stmt) : FunDecl :=
  ⟨m, [⟨.read, "self", self⟩, ⟨.mutable, "writer", .struct writerName⟩], .noneType, body, none, false⟩

/-- The struct `sd` with the default `default` that a trait of the library has
for its methods `base`, and the name of the one that the trait uses. It is `own`, the
method of the struct that fits, which stands for the default, or else the default. That
is one more overload, under the name of one that it displaces (`displaces`), if
any. -/
def withDefault (sd : StructDecl) (base : Name) (own : Option FunDecl) (default : Name → FunDecl) :
    Name × StructDecl :=
  let last := overloadName base (sd.methods.countP (baseName ·.name == base))
  match own, sd.methods.find? fun fd => baseName fd.name == base && displaces (default "") fd with
  | some fd, _ => (fd.name, sd)
  | none, some raising =>
    let ms := sd.methods.map fun fd => if fd.name == raising.name then { fd with name := last } else fd
    (raising.name, { sd with methods := ms ++ [default raising.name] })
  | none, none => (last, { sd with methods := sd.methods ++ [default last] })

/-- The struct `sd` with its writers, if it declares `Writable`:
`Writable`'s default (`defaultBody`) as one more `write_to` unless it has one
that fits (`ownWriter?`, `withDefault`), and the method that `print` calls
(`writeMethod`), a call of the one of the two that it has. The default of
`write_repr_to` stands beside its own ones too, and beside a field of that name,
which is an error (`duplicate`). -/
def withWriters (prog : Program) (sd : StructDecl) : StructDecl :=
  if sd.trait || sd.archetype || !conformsTo prog (.struct sd.name) "Writable" then sd
  else
    let default := match prog.cases.find? (·.name == sd.name) with
      | some t => caseWriter prog t sd
      | none => defaultBody prog sd
    let self := ownType prog sd.name
    let (writer, sd') := withDefault sd "write_to" (ownWriter? prog sd) (writerDecl self · default)
    let given := [Expr.place (.var "self"), .place (.var "writer")]
    let repr := [Stmt.expr (.call (functionName reprWriter [Print.tyText (.struct sd.name)]) given)]
    let m := "write_repr_to"
    let sd' := if sd.methods.any (baseName ·.name == m) || (sd.fields.lookup m).isSome
      then (withDefault sd' m (ownWriter? prog sd m) (writerDecl self · repr)).2 else sd'
    let body := [Stmt.expr (.call (methodCallee sd.name writer) given)]
    { sd' with methods := sd'.methods ++ [writerDecl self writeMethod body] }

end MojoGrimoire.Parse
