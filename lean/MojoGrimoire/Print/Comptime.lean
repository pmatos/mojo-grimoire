import MojoGrimoire.Print.Expr

/-!
Printing what a program declares at compile time (#1814): parameters in
brackets, claims, and constants.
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

/-- The origin parameters that the pointers in a type name, each with what
such a pointer may do. -/
def typeOrigins : Ty → List (Name × PointerKind)
  | .listIter t (.pointer k (.parts ps)) =>
    ps.filterMap (fun p => (originName? p.root).map (·, k)) ++ typeOrigins t
  | .list t | .array t _ | .listIter t _ => typeOrigins t
  | _ => []

/-- The parameters in brackets of the function `fd` that its types name as
origins, `[o: Origin]`, which only those types record (#1822). -/
def originParams (fd : FunDecl) : List CtParam :=
  let named := (fd.params.map (·.ty) ++ [fd.result]).flatMap typeOrigins
  (named.map (·.1)).eraseDups.map fun o =>
    { name := o, bounds := [match named.lookup o with
        | some .changing => "MutOrigin"
        | some .reading => "ImmOrigin"
        | _ => "Origin"] }

/-- The texts of the constants of `owner` that stand after exactly `k`
other declarations or members, or after more when `k` is the number of all
of them. -/
def constTexts (prog : Program) (owner : Option Name) (k size : Nat) : List String :=
  (prog.constants.filter fun c => c.owner == owner && (c.before == k || (k == size && c.before > k))).map
    fun c => constText c.name c.sig c.ty c.value

end MojoGrimoire.Print
