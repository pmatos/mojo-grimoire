import MojoGrimoire.Print.Expr
import MojoGrimoire.Core.Foreign

/-!
Printing what a program declares at compile time (#1814): parameters in
brackets, claims, and constants; and its imports.
-/

namespace MojoGrimoire.Print

open MojoGrimoire.Core

/-- The text of a parameter in brackets: its name, its bounds or its type,
and its default value. -/
def ctParamText (p : CtParam) : String :=
  let bound := if !p.bounds.isEmpty then ": " ++ " & ".intercalate p.bounds
    else if p.ty == .unknown then "" else ": " ++ tyText p.ty
  (if p.kind == .variadic then "*" else "") ++ p.name ++ bound ++ (p.default.map (" = " ++ exprText 0 ·)).getD ""

/-- The texts of the parameters `ps` after one of the kind `last`, with the
marks `//`, after those that take no argument in brackets, and `*`, before
those that take theirs by name. -/
def ctParamTexts (last : CtKind) : List CtParam → List String
  | [] => if last == .inferred then ["//"] else []
  | p :: ps =>
    (if last == .inferred && p.kind != .inferred then ["//"] else []) ++
    (if p.kind == .keyword && last != .keyword && last != .variadic then ["*"] else []) ++
    ctParamText p :: ctParamTexts p.kind ps

/-- The parameters of the signature `sig` in brackets; nothing when it has
none. -/
def bracketsText (sig : CtSig) : String :=
  if sig.params.isEmpty then "" else "[" ++ ", ".intercalate (ctParamTexts .either sig.params) ++ "]"

/-- The claims of the signature `sig`, after `where`. -/
def claimsText (sig : CtSig) : String :=
  String.join (sig.claims.map (" where " ++ exprText 0 ·))

/-- The text of the constant named `x`, with its parameters, type and
value. -/
def constText (x : Name) (sig : CtSig) (t : Ty) (value : Option Expr) : String :=
  "comptime " ++ x ++ bracketsText sig ++ (if t == .unknown then "" else ": " ++ tyText t) ++
    (value.map (" = " ++ exprText 0 ·)).getD ""

/-- The signature of the declaration that the program keeps under `key`
(`signatureKey`), its type parameters in `generics` included. -/
def signatureOf (prog : Program) (key : Name) : CtSig :=
  (prog.signatures.lookup key).getD
    { params := ((prog.generics.lookup key).getD []).map fun (t, bs) => { name := t, bounds := bs } }

/-- The texts of the constants of `owner` that stand after exactly `k`
other declarations or members, or after more when `k` is the number of all
of them. One that an import declares stands in the import (`importLines`). -/
def constTexts (prog : Program) (owner : Option Name) (k size : Nat) : List String :=
  (prog.constants.filter fun c =>
      c.owner == owner && !c.isForeign && (c.before == k || (k == size && c.before > k))).map
    fun c => constText c.name c.sig c.ty c.value

/-- The imports that the program `prog` needs: that of `Hasher`, when one of
its functions or methods takes a hasher, and those of the functions that it
imports and of the names of `std.ffi` that it declares (#1907). -/
def importLines (prog : Program) : List String :=
  let funs := prog.funs ++ prog.structs.flatMap (·.methods)
  let foreign := (prog.constants.filter (·.isForeign)).map (·.name)
  let imports := [("std.math", prog.imported.filter mathFunctions.contains),
    ("std.testing", prog.imported.filter assertFunctions.contains), ("std.ffi", foreign)]
  (if funs.any (·.params.any (·.ty == .struct hasherName)) then ["from std.hash import Hasher"] else []) ++
    imports.filterMap fun (m, xs) => if xs.isEmpty then none else some (s!"from {m} import " ++ ", ".intercalate xs)

end MojoGrimoire.Print
