import MojoGrimoire.Check.HeldTypes
import MojoGrimoire.Parse.Generics
import MojoGrimoire.Parse.LockSource

/-!
The types of locks in the text of a program (#2510). A struct of the program is printed with its origin
parameters first (`withOriginParams`), and so are its types. The text of a program does not declare the
types of the library that have an origin, so their arguments keep the order of the library.
-/

namespace MojoGrimoire.Print

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

mutual
/-- The type `t` with `f` applied to the names of the structs in it. -/
def Ty.mapStructs (f : Name → Name) : Ty → Ty
  | .struct s => .struct (f s)
  | .list t => .list (Ty.mapStructs f t)
  | .listIter t k => .listIter (Ty.mapStructs f t) k
  | .array t n => .array (Ty.mapStructs f t) n
  | .fn ps r effect => .fn (FnParams.mapStructs f ps) (Ty.mapStructs f r) effect
  | t => t

/-- The parameters `ps` of a function type, each mapped (`Ty.mapStructs`). -/
def FnParams.mapStructs (f : Name → Name) : FnParams → FnParams
  | .nil => .nil
  | .cons x c t ps => .cons x c (Ty.mapStructs f t) (FnParams.mapStructs f ps)
end

/-- The name `s` of a type of a file that imports `imports`. A type of `lockSlots` says where each of its origins
stands (`heldSlot`), by the parameter's name if a position does not give it. -/
def lockTypeName (imports : List Name) (s : Name) : Name :=
  let (b, os) := heldParts s
  let g := (b.takeWhile (· != '[')).toString
  match (lockSlots imports).lookup g with
  | none => s
  | some slots =>
    if b.endsWith "[0]" && slots.all (·.kind.isSome) then b else
    if os.isEmpty || b.endsWith "[]" || (b == g && os.all (·.2 == .open)) then s else
    let args := (slots.filter (·.kind.isSome)).zipIdx.map fun (p, k) =>
      if b == g || p.place == .inferred then s!"{p.name}={heldSlot k}" else heldSlot k
    let before := if b == g then b ++ "[" else (b.dropEnd 1).toString ++ ", "
    heldName (before ++ ", ".intercalate args ++ "]") os

/-- The program `prog`, in which each type of a lock says where its origins stand (`lockTypeName`), and so does
what a construction of it calls. -/
def withLockTypes (prog : Program) : Program :=
  if (lockSlots prog.imported).isEmpty then prog else
  let named := lockTypeName prog.imported
  let ty := Ty.mapStructs named
  let ex : Expr → Expr
    | .list (.struct s) [.call f args] =>
      let b := heldStruct s
      let same := b.takeWhile (· != '[') == f.takeWhile (· != '[')
      .list (.struct s) [.call (if same && (b.splitOn (heldSlot 0)).length > 1 then b else f) args]
    | e => e
  let prog := mapFuns prog (FunDecl.mapIn ty ex)
  { prog with
    structs := prog.structs.map fun sd => { sd with fields := sd.fields.map fun (x, t) => (x, ty t) }
    constants := prog.constants.map fun c => { c with value := c.value.map (Expr.mapIn ty ex) } }

end MojoGrimoire.Print
