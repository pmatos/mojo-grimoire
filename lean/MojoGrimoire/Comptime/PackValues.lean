import MojoGrimoire.Comptime.PackTargets

/-!
All the arguments for `*a: *Ts` as one value, as `g(a)` passes them (#1917).

The value has a type of its own, a `VariadicPack`. The function `g` has a type parameter
for it and cannot tell what the value holds: it writes the value, if each
argument can be written, or does nothing with it. The value is not copied implicitly.
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The type of such a value whose arguments can all be written. -/
def packValueName : Name := "VariadicPack"

/-- The type of such a value whose arguments cannot all be written. -/
def mutePackName : Name := "VariadicPack_"

/-- The text of the first type. A value holds the texts that writing it gives. -/
def packValueSource : String := "
struct VariadicPack:
    var _text: String
    var _shown: String

    def __init__(out self, var text: String, var shown: String):
        self._text = text^
        self._shown = shown^

    def write_to(self, mut w: Some[Writer]):
        w._writeOne(self._text)

    def write_repr_to(self, mut w: Some[Writer]):
        w._writeOne(self._shown)
"

/-- The program `out` with the types of such values. -/
def withPackValues (out : Program) : Program :=
  if out.structs.any (·.name == mutePackName) then out else
  let mute : StructDecl := { name := mutePackName, fields := [], copying := .none, fieldwiseInit := true, init := none, deinit := none
                             methods := [], conformances := ["Copyable", "Movable"] }
  let written := (fromSource [] [] packValueSource).map fun sd =>
    { sd with copying := .none, conformances := ["Copyable", "Movable", "Writable"] }
  let name := "std.builtin.variadics.VariadicPack[False, {}, {}, <unprintable>, <unprintable>, False, {}]"
  { out with
    structs := out.structs ++ written.toList ++ [mute]
    shown := (packValueName, name) :: (mutePackName, name) :: out.shown }

/-- The value of the `n` arguments for `p`. An argument of a type of the program writes itself with code that may do
more, which is outside the subset, and so is one that the program can see die where the value is moved, as `moved`
says. -/
def packValue (sc : Scope) (x : Name) (p : Param) (n : Nat) (moved : Bool := false) : M Expr := do
  let qs := packPlaces p n
  modify fun st => { st with out := withPackValues st.out }
  let ts ← qs.mapM fun q => do pure ((← typeOf sc (.place q)).getD .unknown)
  let structs := (← get).structs.map (·.1)
  let own := ts.any fun t => (Ty.structNames t).any structs.contains
  if own && moved then outside s!"`{x}` moved as a value, which holds arguments of types of the program"
  if (← unwritable sc qs).isSome then return .call mutePackName []
  if own then
    outside s!"`{x}` as a value, which holds arguments that write themselves"
  pure (.call packValueName [packText (qs.map .place), packRepr p ts !(← get).checking])

/-- The arguments `args` of a call of the function `f`, where `a` alone is one value for a parameter whose type is a type
parameter. -/
def packArgs (r : Reader) (sc : Scope) (f : Name) (args : List Expr) : M (List Expr) := do
  let [fd] := (← get).source.funs.filter (·.name == f) | return args
  let sig := ((signature? (← get).source f).getD {}).params
  if fd.params.length != args.length then return args
  (args.zip fd.params).mapM fun (e, p) => do
    let some q := (match e with | .place q | .transfer q => some q | _ => none) | return e
    let moved := e matches .transfer _
    unless sig.any (fun s => p.ty == .struct s.name) do return e
    let some (.pack d n _) ← caught (r.known sc q) fun _ => pure none | return e
    if moved && !d.conv == .owned then return ← erroneous sc (.transferFromBorrowed q)
    if p.conv == .owned && !moved then erroneous sc (.implicitCopy (.struct packValueName))
    else if p.conv == .read || moved then packValue sc (placeRoot q) d n moved
    else pure e

end MojoGrimoire.Comptime
