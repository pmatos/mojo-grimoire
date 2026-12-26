import MojoGrimoire.Check.PointerPlaces

/-!
The origins in the types that a function declares (#1822), found before its
body is read.

A parameter `p: Pointer[T, _]` takes a pointer of any origin, which its type
names after the parameter (`MojoGrimoire.Core.openRoot`). An origin written
with a parameter, such as `origin_of(a)`, is the place of what is passed for
it, and `p.origin` the origin of the pointer passed for `p`. A pointer to what
is passed `mut` or `var` may change it, one to a `read` parameter may not, and
one to a `ref` parameter as what is passed for it may.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The type `t` of the parameter `x`, where the origin that it leaves open is
that of what is passed for `x`. A struct may leave several open, each one of
its own. -/
def openOrigins (x : Name) (t : Ty) : Ty :=
  let opened (root : Name) (k : PointerKind) (o : PointerOrigin) := match o with
    | .open => (if k == .inferred then .same [root] else k, .parts [⟨root, []⟩])
    | o => (k, o)
  match t with
  | .struct s =>
    let (b, os) := heldParts s
    .struct (heldName b (os.zipIdx.map fun ((k, o), i) => opened (openRoot (if i == 0 then x else s!"{x}.{i}")) k o))
  | t => mapOrigins (opened (openRoot x)) t

/-- The parameter `p` in the body of its function: the place of what is passed
for it. -/
def paramLocated (p : Param) : Located :=
  ⟨p.ty, .parts [⟨p.name, []⟩], match p.conv with
    | .read => .reading
    | .ref => .same [p.name]
    | _ => .changing⟩

/-- Whether the function `fd` has a pointer in the type of a parameter or of its
result, or gives a reference to a part of a parameter, so that its signature
names origins to resolve. -/
def FunDecl.namesPointer (fd : FunDecl) : Bool :=
  holdsPointer fd.result || fd.params.any (holdsPointer ·.ty) || (fd.origin.getD []).any (!·.steps.isEmpty)

/-- Whether an origin in the signature of the function `fd` names a field: only
the declarations of a program tell its type. -/
def FunDecl.namesField (fd : FunDecl) : Bool :=
  ((fd.result :: fd.params.map (·.ty)).flatMap originParts ++ fd.origin.getD []).any (·.steps.any (· matches .field _))

/-- Whether an origin in the signature of the function `fd` names what a value holds or points to, as
`origin_of(o[])` does, or what a subscript of a struct such as a dictionary gives, `origin_of(d[k])`: only the
declaration of its type tells which place that is. -/
def FunDecl.namesPointee (fd : FunDecl) : Bool :=
  let subscripts := fd.params.any (·.ty matches .struct _)
  ((fd.result :: fd.params.map (·.ty)).flatMap originParts ++ fd.origin.getD []).any (·.steps.any fun
    | .pointee => true
    | .index | .indexBy _ => subscripts
    | _ => false)

/-- The function `fd` with the origins in the types of its parameters and of
its result resolved, each by the parameters before it. -/
def FunDecl.origins (prog : Program) (fd : FunDecl) : FunDecl :=
  if !FunDecl.namesPointer fd then fd else
  let env (ps : List Param) : OriginEnv := fun x => (ps.find? (·.name == x)).map paramLocated
  let params := fd.params.foldl (init := []) fun ps p =>
    ps ++ [{ p with ty := if p.conv == .out then p.ty else openOrigins p.name (resolveOrigins prog (env ps) p.ty) }]
  let params := params.map fun p => if p.conv == .out then { p with ty := resolveOrigins prog (env params) p.ty } else p
  let origin := fd.origin.map (·.flatMap fun o =>
    (o.resolve prog (env params)).elim [o] fun l => if l.origin.places.isEmpty then [o]
      else l.origin.places.map fun q => { q with steps := q.steps ++ o.canChange?.toList.map .mut })
  { fd with params, origin, result := resolveOrigins prog (env params) fd.result }

/-- The declared functions of the program `prog`, methods included. -/
def signatures (prog : Program) : List FunDecl :=
  prog.funs ++ prog.structs.flatMap fun sd => sd.init.toList ++ sd.replacedInits ++ sd.methods

/-- The program `target` with the origins in every signature resolved by the declarations of `prog`
(`FunDecl.origins`). -/
def declaredOrigins (prog target : Program) : Program :=
  { target with
    structs := target.structs.map fun sd =>
      { sd with init := sd.init.map (FunDecl.origins prog),
                replacedInits := sd.replacedInits.map (FunDecl.origins prog),
                methods := sd.methods.map (FunDecl.origins prog) }
    funs := target.funs.map (FunDecl.origins prog) }

end MojoGrimoire.Parse
