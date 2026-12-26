import MojoGrimoire.Check.Operators
import MojoGrimoire.Core.StaticMethods
import MojoGrimoire.Parse.Stmt

/-!
Overloads of a method that the language calls with its receiver alone, as `Int(x)`
calls `x.__int__()`.

Such a call names no declaration, and only the one that takes nothing but the receiver
fits it. This one is therefore put before the others of its name, where a
call that looks for the method by its name finds it. Calls that write the name
choose among all of them.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- Whether the language calls a method of the name `m` where no name of a method is written. The
declarations of one that gives a condition to MLIR keep their order, in which each is checked. -/
def isCalledName (m : Name) : Bool :=
  m == "copy" || m.startsWith "__" && m.endsWith "__" && !m.startsWith "__mlir"

/-- The methods `ms` with the `i`th and the `j`th in each other's place. -/
def exchanged (ms : List FunDecl) (i j : Nat) : List FunDecl :=
  ms.mapIdx fun k fd => if k == i then ms.getD j fd else if k == j then ms.getD i fd else fd

/-- The name `x`, or the other one of `a` and `b` when it is one of them. -/
def otherName (a b x : Name) : Name := if x == a then b else if x == b then a else x

/-- The entries `es` of the declarations of a program with the names `a` and `b` in each other's place. -/
def exchangedKeys {α : Type} (a b : Name) (es : List (Name × α)) : List (Name × α) :=
  es.map fun (k, x) => (otherName a b k, x)

/-- The program `prog` with the declaration of the method `m` of the struct `s` that takes only the receiver, and nothing
in brackets, before the others of its name. One of an operator that needs another operand stays in its place, in which
its error comes. -/
def calledFirst (prog : Program) (s m : Name) : Program :=
  let key := signatureKey (some s) m
  let bracketed (k : Nat) := (prog.signatures.lookup (key k)).isSome || k == 0 && (prog.generics.lookup (key 0)).isSome
  match prog.structs.find? (·.name == s) with
  | none => prog
  | some sd =>
    let own := sd.methods.zipIdx.filter (·.1.name == m)
    let first := own.zipIdx.find? fun ((fd, i), k) => fd.params.length == 1 && !sd.staticAt i && !bracketed k &&
      (MojoGrimoire.Check.operatorMisfit fd).isNone
    match own.head?, first with
    | some (_, i), some ((_, j), k) =>
      if k == 0 then prog else
      let (a, b) := (s ++ "." ++ m, overloadName (s ++ "." ++ m) k)
      -- Only the first of a name keeps its type parameters among the `generics`.
      let moved := (prog.generics.lookup a).toList.map fun tps => (key k, plainSig tps)
      { prog with
        structs := prog.structs.map fun sd => if sd.name != s then sd else
          { sd with methods := exchanged sd.methods i j, statics := sd.statics.map (otherName m (overloadName m k)) }
        generics := prog.generics.filter (·.1 != a)
        signatures := exchangedKeys (key 0) (key k) prog.signatures ++ moved
        defaults := exchangedKeys a b prog.defaults
        markers := exchangedKeys a b prog.markers
        decorators := exchangedKeys a b prog.decorators }
    | _, _ => prog

/-- The program `prog` where each struct that can be copied, and that declares methods named `copy` but none that
takes the receiver alone or nothing at all, has the one with the receiver too, which makes the copy that `copy=` does. -/
def withPlainCopies (prog : Program) : Program :=
  { prog with structs := prog.structs.map fun sd =>
      let own := sd.methods.zipIdx.filter (·.1.name == "copy")
      let plain := own.any fun (fd, i) => fd.params.isEmpty || fd.params.length == 1 && !sd.staticAt i
      if sd.copying == .none || own.isEmpty || plain then sd else
        -- A struct with parameters is `Self` until they are given.
        let generic := (prog.generics.lookup sd.name).isSome || (prog.signatures.lookup sd.name).isSome
        let self := if generic then "Self" else sd.name
        { sd with methods := sd.methods ++
            [{ name := "copy", params := [⟨.read, "self", .struct sd.name⟩], result := .struct self
               body := [.ret (some (.call self [keywordArg "copy" (.place (.var "self"))]))] }] } }

/-- The program `prog` with the `copy` of `withPlainCopies`, and `calledFirst` for each method that the language calls
(`isCalledName`) and that a struct declares several times. -/
def withCalledFirst (prog : Program) : Program :=
  let prog := withPlainCopies prog
  let repeated := prog.structs.flatMap fun sd =>
    ((sd.methods.map (·.name)).filter fun m => isCalledName m && sd.methods.countP (·.name == m) > 1).eraseDups.map (sd.name, ·)
  repeated.foldl (fun p (s, m) => calledFirst p s m) prog

end MojoGrimoire.Parse
