import MojoGrimoire.Parse.PackBody

/-!
Functions that take any number of arguments, `def f(*xs: X)` (#1917).

A call that gives `n` arguments to `*xs` is a call of the function that has
`n` parameters of type `X` in that place. So each such declaration is replaced
by copies of it (`packCopy`), one for each number of arguments that the
program's calls give, and one for a single argument, which keeps the name of the
declaration, is checked whether the function is called or not, and stands for
it where a call chooses among overloads.

In a copy, `xs` is a reference to all these parameters as one array
(`gatherName`): what uses an element uses them all, so they die together.
A loop over it is one over its indices, and `*xs` in a call gives each
parameter (`MojoGrimoire.Parse.Pack.block`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The name of the declaration in `Program.generics`. -/
def PackDecl.key (d : PackDecl) (name : Name := d.fd.name) : Name := d.owner.elim name (· ++ "." ++ name)

/-- Whether the function `fd` has a parameter `*xs`. -/
def hasPack (fd : FunDecl) : Bool := fd.params.any fun p => (packOf? p.name).isSome

/-- The parameters `ps` with `n` for the one that takes any number. -/
def spreadParams (n : Nat) (ps : List Param) : List Param :=
  ps.flatMap fun p => match packOf? p.name with
    | some x => (List.range n).map fun j => { p with name := packCopy x j }
    | none => [p]

/-- The function that gathers the `n` arguments of the copy `f` of `d` into one
array, which its body never runs: it returns a reference to its parameters. -/
def packGather (f : Name) (t : Ty) (n : Nat) : FunDecl :=
  let xs := (List.range n).map (packCopy "e")
  { name := gatherName f, params := xs.map (⟨.ref, ·, t⟩), result := .array t n
    body := [.whileLoop (.bool true) [.pass]], origin := some xs }

/-- The function that gives a reference to one element to the copy `f` of a
declaration (`packGather`). It may refer to `v` too, which cannot change, so
nothing changes through it. -/
def packElement (f : Name) (t : Ty) : FunDecl :=
  { name := elementName f, params := [⟨.ref, "e", t⟩, ⟨.read, "v", .struct packStruct.name⟩], result := t
    body := [.whileLoop (.bool true) [.pass]], origin := some ["e", "v"] }

/-- The copy of `d` with the name `name` that takes `n` arguments, and the
functions that give it references to them. Calls run a copy of another name than
the declaration's, whose parameters have the order of `packFirst`. `args` are the type arguments of the
call that does. No reference to `xs` can be returned: such a declaration returns
one to a variable of its own. -/
def PackDecl.copy (prog : Program) (ds : List PackDecl) (d : PackDecl) (name : Name) (n : Nat) (args : List Name) :
    FunDecl × List FunDecl :=
  match d.pack with
  | none => (d.fd, [])
  | some p =>
    let (x, t) := (bareName p.name, p.ty)
    let f := d.key name
    let given (g : Name) : Name := if args.isEmpty then g else instanceName g args
    let b : Pack := { decl := d, param := p, size := n, ds, names := [x], element := given (elementName f) }
    let all := if n == 0 then Stmt.decl x (.array t 0) (some (.list (.array t 0) [])) else
      .refDecl x (.call (given (gatherName f)) (b.places.map .place))
    let params := spreadParams n d.fd.params
    let params := if name == d.fd.name then params else packFirst (·.name) d.receiver params
    let value := Stmt.decl b.bare .unknown (some (.call packValue.name []))
    let body := b.block prog 0 d.fd.body
    let body := if namedIn b.bare body then value :: body else body
    let fd := { d.fd with name, params, body := all :: unusedBefore d.fd.params body ++ body }
    if d.fd.origin.any fun os => os.any fun o => o == x || o.startsWith (x ++ ".") then
      ({ fd with result := .struct packStruct.name, body := [value, .ret (some (.place (.var b.bare)))]
                 origin := if n == 0 then none else some [packCopy x 0] }, [])
    else
      (fd, (if n == 0 then [] else [packGather f t n]) ++ if p.conv == .read then [] else [packElement f t])

/-- The name in `Expr.callSizes` of a call of the value of the variable `f`. -/
def valueName (f : Name) : Name := "$value " ++ f

mutual
/-- The calls in the place `p`, each by the name it is written with and the
number of its arguments given by position, or by the name that it is bound to. -/
def Place.callSizes : Place → List (Name × Nat)
  | .var _ => []
  | .field p _ | .transferred p => Place.callSizes p
  | .index p i =>
    let n := ((indices? i).map (·.length)).getD 1
    ("__getitem__", n) :: ("__setitem__", n) :: Place.callSizes p ++ Expr.callSizes i
  | .deref _ e => Expr.callSizes e

/-- The calls in the expression `e` (`Place.callSizes`). A call of a name may be
one of the value of a variable. -/
def Expr.callSizes : Expr → List (Name × Nat)
  | .place p | .transfer p | .copy p => Place.callSizes p
  | .call f args =>
    let n := args.countP fun e => (splitKeyword e).1.isNone
    (match boundName? f with
      | some g => [(boundCallee (calleeTurns g).2, 0)]
      | none => [(calledName f, n), (valueName f, n)]) ++ Expr.listCallSizes args
  | .method p m args =>
    ((decodeInstance m).elim m (·.1), args.countP fun e => (splitKeyword e).1.isNone) ::
      Place.callSizes p ++ Expr.listCallSizes args
  | .unary _ x | .temp _ x => Expr.callSizes x
  | .binary _ x y => Expr.callSizes x ++ Expr.callSizes y
  | .list _ es | .listInit _ es => Expr.listCallSizes es
  | .callValue _ c args => ("__call__", args.length) :: Expr.callSizes c ++ Expr.listCallSizes args
  | .withDrops x .. => Expr.callSizes x
  | _ => []

/-- The calls in the expressions `es` (`Place.callSizes`). -/
def Expr.listCallSizes : List Expr → List (Name × Nat)
  | [] => []
  | e :: es => Expr.callSizes e ++ Expr.listCallSizes es
end

mutual
/-- The calls in the statement `s` (`Place.callSizes`). -/
def Stmt.callSizes : Stmt → List (Name × Nat)
  | .decl _ _ init => (init.map Expr.callSizes).getD []
  | .refDecl _ e | .expr e | .discard e => Expr.callSizes e
  | .assign p e => Place.callSizes p ++ Expr.callSizes e
  | .print args => Expr.listCallSizes args
  | .ifElse c x y => Expr.callSizes c ++ Stmt.blockCallSizes x ++ Stmt.blockCallSizes y
  | .whileLoop c body => Expr.callSizes c ++ Stmt.blockCallSizes body
  | .ret value => (value.map Expr.callSizes).getD []
  | _ => []

/-- The calls in the statements `body` (`Place.callSizes`). -/
def Stmt.blockCallSizes : List Stmt → List (Name × Nat)
  | [] => []
  | s :: rest => Stmt.callSizes s ++ Stmt.blockCallSizes rest
end

/-- The calls in the program (`Place.callSizes`). A call of a name that is a
declaration's or `String`'s calls the value of no variable. -/
def programCallSizes (prog : Program) : List (Name × Nat) :=
  let bodies := prog.funs.map (·.body) ++ prog.structs.flatMap fun sd =>
    (sd.init.map (·.body)).toList ++ sd.deinit.toList ++ sd.methods.map (·.body)
  let declared := "String" :: (prog.funs.map (·.name) ++ prog.structs.map (·.name))
  let values := declared.map valueName
  (bodies.flatMap Stmt.blockCallSizes).eraseDups.filterMap fun (f, n) =>
    if !f.startsWith (valueName "") then some (f, n) else if values.contains f then none else some ("__call__", n)

/-- The declaration `fd` with each type parameter `tps` of the generic function
`g` written as in the source again, not as its archetype. -/
def withoutArchetypes (g : Name) (tps : List (Name × List Name)) (fd : FunDecl) : FunDecl :=
  let σ := tps.map fun (t, _) => (archetypeName g t, t)
  FunDecl.mapIn (Ty.substStructs (σ.map fun (a, t) => (a, .struct t))) (renameCall σ) fd

/-- The name of the copy of `d` that takes `n` arguments. An initializer takes
an overload name after those of the struct's own (`initCopy`). -/
def PackDecl.copyName (prog : Program) (d : PackDecl) (n : Nat) : Name :=
  match (d.owner.bind (findStruct prog)), initName d.fd.name with
  | some sd, true => initCopy sd "__init__" ((overloadIndex d.fd.name).getD 0) n
  | _, _ => packCopy d.fd.name n

/-- The numbers of arguments that the calls `sizes` may give the `*xs` of `d`:
those left when the parameters before it have theirs. A method's receiver may
be an argument or not. A bound call names the copy itself. -/
def PackDecl.sizes (prog : Program) (d : PackDecl) (sizes : List (Name × Nat)) : List Nat :=
  let bound := (sizes.filterMap fun (f, _) => boundName? f).filter fun f => f.contains '*' || f.contains '$'
  let copied := if bound.isEmpty then [] else
    (List.range (bound.length + 64)).filter fun n => bound.contains (d.key (d.copyName prog n))
  copied ++ (sizes.filter (·.1 == d.called)).flatMap (fun (_, n) =>
    if d.owner.isSome then [n - d.before, n + 1 - d.before] else [n - d.before]) |>.eraseDups

/-- The program `prog` with the generic function `key` recorded, if it has type
parameters `tps`, and its archetypes declared. -/
def declareGeneric (prog : Program) (key : Name) (tps : List (Name × List Name)) : Program :=
  if tps.isEmpty then prog else
    withArchetypesOf { prog with generics := prog.generics ++ [(key, tps)] } key tps

/-- The program `prog` with the copy of `d` that takes `n` arguments. -/
def addCopy (ds : List PackDecl) (prog : Program) (d : PackDecl) (n : Nat) : Program :=
  let name := d.copyName prog n
  let (fd, helpers) := d.copy prog ds name n (d.generics.map (·.1))
  let prog := match d.owner with
    | some s =>
      let prog := Program.adding prog [(s, fd)] helpers
      { prog with structs := prog.structs.map fun (sd : StructDecl) => if sd.name != s then sd else
          { sd with statics := if sd.statics.contains d.fd.name then sd.statics ++ [name] else sd.statics
                    required := if sd.required.contains d.fd.name then sd.required ++ [name] else sd.required } }
    | none => Program.adding prog [] (fd :: helpers)
  let prog := helpers.foldl (fun prog g => declareGeneric prog g.name d.generics) prog
  declareGeneric prog (d.key name) d.generics

/-- The declaration `fd` of the program `prog` as its copy for one argument,
under its own name, with the functions that it needs. -/
def PackDecl.single (prog : Program) (ds : List PackDecl) (d : PackDecl) : FunDecl × List FunDecl :=
  let g := d.key
  let (fd, helpers) := d.copy prog ds d.fd.name 1 (d.generics.map (archetypeName g ·.1))
  (fd, helpers.map (withoutArchetypes g d.generics))

/-- The declarations with a parameter `*xs`. -/
def packDecls (prog : Program) : List PackDecl :=
  let decl (owner : Option Name) (fd : FunDecl) : Option PackDecl :=
    let d : PackDecl := { owner, fd }
    d.pack.map fun p => { d with
      generics := (prog.generics.lookup d.key).getD []
      receiver := owner.any fun s => !(findStruct prog s).any (·.statics.contains fd.name)
      writable := printable prog p.ty }
  prog.funs.filterMap (decl none) ++ prog.structs.flatMap fun sd =>
    (sd.methods ++ sd.init.toList).filterMap (decl (some sd.name))

/-- Adds the copies of the declarations `ds` that the program's calls need,
which are not `done`, and those that the bodies of the copies need, in at
most `fuel` rounds. -/
def packRounds (ds : List PackDecl) : Nat → List (Name × Nat) → Program → Program
  | 0, _, prog => prog
  | fuel + 1, done, prog =>
    let sizes := programCallSizes prog
    let wanted := (ds.flatMap fun d => (d.sizes prog sizes).map (d, ·)).filter fun (d, n) => !done.contains (d.key, n)
    if wanted.isEmpty then prog else
      packRounds ds fuel (done ++ wanted.map fun (d, n) => (d.key, n)) (wanted.foldl (fun p (d, n) => addCopy ds p d n) prog)

/-- The expression `e`, outside a function with a parameter `*xs`, without any
`*e` in a call: nothing has a type that it can give (`unpackIn`). -/
def withoutUnpacks (prog : Program) (ds : List PackDecl) : Expr → Expr
  | .call f args => .call f (without f args)
  | .method p m args => .method p m (without m args)
  | .callValue t c args => .callValue t c (without "" args)
  | e => e
where
  /-- The arguments `args` of a call of `f`. -/
  without (f : Name) (args : List Expr) : List Expr :=
    unpackIn prog ds (.call packValue.name []) f args fun _ _ => none

/-- The expression `e` with any `*e` left among the arguments of a `print`
rejected. -/
def withoutPrintedUnpacks : Expr → Expr
  | .call f args => if f == unpackCall then .call (misboundCallee .unpack) args else .call f args
  | e => e

/-- The program `prog` with each function that takes any number of arguments
replaced by its copies. -/
def withPacks (prog : Program) : Program :=
  let ds := packDecls prog
  let unpacks := (programCallSizes prog).any (·.1 == unpackCall)
  if ds.isEmpty && !unpacks then prog else
    let one (owner : Option Name) (fd : FunDecl) : FunDecl := if !hasPack fd then fd else
      match ds.find? fun d => d.owner == owner && d.fd == fd with
      | some d => (d.single prog ds).1
      | none => (PackDecl.single prog ds { owner, fd }).1
    let base : Program := { prog with
      funs := prog.funs.map (one none)
      structs := prog.structs.map fun (sd : StructDecl) => { sd with
        init := sd.init.map (one (some sd.name)), methods := sd.methods.map (one (some sd.name))
        replacedInits := sd.replacedInits.map (one (some sd.name)) } }
    let base := ds.foldl (init := base) fun p d => (d.single prog ds).2.foldl (init := p) fun p g =>
      declareGeneric (Program.adding p [] [g]) g.name d.generics
    let base := if unpacks then
        mapFuns (mapFuns base (FunDecl.mapIn id (withoutUnpacks prog ds))) (FunDecl.mapIn id withoutPrintedUnpacks) else base
    let all := packRounds (ds.map fun d => { d with fd := withoutArchetypes d.key d.generics d.fd }) 8 [] base
    let refused := (programCallSizes all).any (·.1 == packPlace.name)
    { all with structs := all.structs ++ [packStruct]
               funs := (if refused then [packPlace] else []) ++ all.funs ++ [packValue, packIndex] }

end MojoGrimoire.Parse
