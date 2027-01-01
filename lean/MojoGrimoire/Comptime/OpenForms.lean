import MojoGrimoire.Comptime.FunctionTraits
import MojoGrimoire.Comptime.Opened

/-!
Function types with an argument whose type is left open, `def(Some[Writable]) -> None` (#2504): that is a
parameter in brackets with no name, so the type is one with brackets
(`tests/sweep/lambda-forms-open/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- Whether the type `t` of an argument leaves a parameter open in the declaration `owner` of `p`. -/
def leavesOpen (p : Program) (owner : Option Name) (t : Ty) : Bool :=
  !(openTy p owner 100 true "_0" t).2.isEmpty

/-- The function type that bounds a type and has the text `k`, with empty brackets just where one of its
arguments leaves a parameter open. -/
def openForm (p : Program) (owner : Option Name) (k : Name) : Name :=
  let plain := if k.startsWith "def[]" then "def" ++ (k.drop 5).toString else k
  match traitType? plain with
  | some (.fn ps ..) => if ps.types.any (leavesOpen p owner) then "def[]" ++ (plain.drop 3).toString else plain
  | _ => k

/-- Such a type in place of the type `t`: a `thin` one is the name of its text then. -/
def openFormTy (p : Program) (owner : Option Name) (t : Ty) : Ty :=
  match t with
  | .fn ps r _ =>
    if (appliedGeneric? r).isNone && ps.types.any (leavesOpen p owner) then .struct ("def[]" ++ (Print.tyText t |>.drop 3).toString) else t
  | .struct s => match someBounds? s with
    | some ks => if ks.any isFunctionTrait then .struct s!"Some[{" & ".intercalate (ks.map (openForm p owner))}]" else t
    | none => if isFunctionTrait s then .struct (openForm p owner s) else t
  | t => t

/-- The signature `sig` in brackets with such types in it. -/
def openFormSig (p : Program) (owner : Option Name) (sig : CtSig) : CtSig :=
  { sig with params := sig.params.map fun q => { q with bounds := q.bounds.map (openForm p owner), ty := openFormTy p owner q.ty } }

/-- The parameters `ps` with such types. Only `Some[…]` may hold one. -/
def openFormParams (p : Program) (owner : Option Name) (ps : List Param) : List Param :=
  ps.map fun a => if a.ty matches .struct _ then { a with ty := openFormTy p owner a.ty } else a

/-- The program `p` with such types in its signatures and its constants. -/
def withOpenForms (p : Program) : Program :=
  let owner (key : Name) : Option Name := match key.splitOn "." with
    | [s, _] => some s
    | _ => if p.structs.any (·.name == key) then some key else none
  let mentions (t : Ty) : Bool := (Ty.structNames t).any fun x => (someBounds? x).any (·.any isFunctionTrait)
  let fn (s : Option Name) (fd : FunDecl) : FunDecl :=
    if fd.params.any (mentions ·.ty) then { fd with params := openFormParams p s fd.params } else fd
  { p with
    signatures := p.signatures.map fun (key, sig) => (key, openFormSig p (owner key) sig)
    generics := p.generics.map fun (key, ps) => (key, ps.map fun (x, ks) => (x, ks.map (openForm p (owner key))))
    constants := p.constants.map fun c => { c with
      sig := openFormSig p c.owner c.sig, ty := openFormTy p c.owner c.ty
      value := c.value.map fun e => match e with
        | .call "$type" [.list t es] => .call "$type" [.list (openFormTy p c.owner t) es]
        | .place (.var k) => .place (.var (openForm p c.owner k))
        | e => e }
    funs := p.funs.map (fn none)
    structs := p.structs.map fun sd => { sd with
      methods := sd.methods.map (fn sd.name), conformances := sd.conformances.map (openForm p (some sd.name)) } }

end MojoGrimoire.Comptime
