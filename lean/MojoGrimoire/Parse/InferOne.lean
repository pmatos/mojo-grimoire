import MojoGrimoire.Parse.Growth
import MojoGrimoire.Parse.InstanceRounds

/-!
Inference inside one function among the declarations of a program.

Compile-time code asks for the type of one expression after another, each
the body of a function of its own beside the same declarations
(`MojoGrimoire.Comptime.typeWhere`). What inference makes of the
declarations is found once (`Ready`), and then only each function is
inferred (`Ready.infer`). The result is the function that
`MojoGrimoire.Parse.inferRaw` gives in the program that has it after its
other declarations.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The declarations of the program `source`, as the inference of another
function needs them. `raw` has no bodies (`bodiless`). `base` has the types of
tuples and the functions of the prelude declared that the functions inferred
so far use, `named` has the names and the methods that inference gives them
(`supplied`), and `resolved` are the structs that they resolve in their
order: all of them, if `complete` holds. `copied` tells whether the calls of a
function decide which copies of the declarations there are (`declaresCopies`), and `origins` are the functions of
`originNames`. -/
structure Ready where
  source : Program
  raw : Program
  base : Program
  named : Program
  resolved : List Name
  complete : Bool
  copied : Bool
  origins : List Name

/-- The signatures that inference gives the declarations of the program
`prog`, with no bodies. -/
def inferredSignatures (prog : Program) : Program :=
  let p := supplied prog
  let signature (fd : FunDecl) : FunDecl := { FunDecl.collectionTypes p fd with body := [] }
  { p with
    funs := p.funs.map signature
    structs := p.structs.map fun sd =>
      { sd with init := sd.init.map signature, deinit := none, methods := sd.methods.map signature } }

/-- Whether a function of the program `prog`, an initializer before the last one included, has a parameter `*xs` or `**k`, of
which each call may make a copy (`withPacks`, `withKeywords`, #1917). -/
def declaresCopies (prog : Program) : Bool :=
  let prog := { prog with structs := prog.structs.map fun sd => { sd with methods := sd.methods ++ sd.earlierInits } }
  !(packDecls prog).isEmpty || !(keywordDecls prog).isEmpty

/-- The functions of the program `prog` with an origin in brackets: a body that names one as a value needs the struct
that stands for its type (`withOriginValues`, #934). -/
def originNames (prog : Program) : List Name := (prog.funs.filter (fixedOrigins prog)).map (·.name)

/-- The program `source` made ready, where `base` declares some of the types and
functions that it needs: those that the signatures need join them. -/
def Ready.of (source raw base : Program) : Ready :=
  let base := (neededRounds inferredSignatures base roundLimit).1
  let named := (supplied base).indexed
  let (resolved, complete) := resolvedFrom named (typeOrder named) []
  { source, raw, base, named, resolved, complete, copied := declaresCopies raw, origins := originNames raw }

/-- The declarations of the program `source`, as parsed, made ready, beside the
structs `library` of the library, which are known already. -/
def ready (source : Program) (library : List StructDecl := []) : Ready :=
  let raw := bodiless source
  let base := lowered raw
  Ready.of source raw (writtenTuples { base with structs := base.structs ++ library })

/-- The declarations of `r`, of which `g` speaks of the first `n` structs and
`k` functions, grown by `g`, where `s` is what `g.small` is made ready. Nothing
if a new declaration names something wrong: what is resolved then depends on
its place among all. -/
def Ready.join (r s : Ready) (g : Growth) (n k : Nat) : Option Ready := do
  let base := { g.join n k r.base s.base with
    defaults := r.base.defaults ++ s.base.defaults.drop r.base.defaults.length
    markers := s.base.markers, decorators := s.base.decorators, shown := s.base.shown, cases := s.base.cases }
  let own (p : Ready) := p.named.decorators.drop p.base.decorators.length
  let named := { g.join n k r.named s.named with
    defaults := base.defaults, markers := base.markers, shown := base.shown, cases := base.cases
    decorators := base.decorators ++ own r ++ own s }
  let named := named.indexed
  -- After those that `g` speaks of come the ones that `r` has beside them.
  let new (parts : Array Part) (beside i : Nat) : Bool :=
    if i < parts.size then parts[i]? == some .fresh else i ≥ parts.size + beside
  let ofStruct := new g.structs.toArray (r.base.structs.length - n)
  let structs := named.structs.zipIdx.filter (ofStruct ·.2)
  let funs := (List.range named.funs.length).filter (new g.funs.toArray (r.base.funs.length - k))
  let (resolved, complete) := resolvedFrom named
    (structs.map (fun (sd, i) => .struct i sd.defaultMembers) ++ funs.map .func)
    (r.resolved.filter fun x => !structs.any (·.1.name == x))
  guard complete
  pure { r with base, named, resolved, complete }

/-- The program `source` made ready from `r`, when it has the declarations of
`r.source` and more, or some of them changed: only these are made ready.
Nothing if another part of the program changed. -/
def Ready.grown (r : Ready) (source : Program) : Option Ready := do
  guard (r.complete && source.generics.isEmpty && r.raw.generics.isEmpty)
  let old := r.source
  guard (old.mark == source.mark && old.modules == source.modules && old.signatures == source.signatures &&
    old.constants == source.constants && old.imported == source.imported)
  let structs ← freshOnes sameShape old.structs source.structs
  let funs ← freshOnes sameSignature old.funs source.funs
  let raw := bodiless source
  let (n, k) := (old.structs.length, old.funs.length)
  let g := Growth.of raw structs funs (r.base.structs.drop n)
  let s := ready g.small g.library
  let grown ← r.join s g n k
  -- The default values that were there before, in the order of now.
  let kept (key : Name) : Bool := old.defaults.lookup key == source.defaults.lookup key
  let defaults := if source.defaults.take old.defaults.length == old.defaults then grown.base.defaults else
    s.base.defaults.map fun (key, ds) => (key, if kept key then (r.base.defaults.lookup key).getD ds else ds)
  pure { grown with source, raw, copied := r.copied || s.copied, origins := r.origins ++ s.origins, base := { grown.base with defaults }
                    named := { grown.named with defaults } }

/-- The declarations of `r` with those that `next` has after the ones of
`r.base`, types of the library that some function needs. -/
def Ready.declared (r : Ready) (next : Program) : Ready :=
  let (n, k) := (r.base.structs.length, r.base.funs.length)
  let g := Growth.of next ((List.range next.structs.length).map (· ≥ n)) ((List.range next.funs.length).map (· ≥ k))
  let grown := if r.complete then r.join (Ready.of g.small g.small g.small) g n k else none
  grown.getD (Ready.of r.source r.raw next)

/-- The types of the library that `r` has beside the declarations of its
program and whose names name none of `source`: these are the same in any
program. -/
def Ready.ownLibrary (r : Ready) (source : Program) : List StructDecl :=
  let own := Std.HashSet.ofList (source.structs.map (·.name) ++ source.generics.map (·.1))
  (r.base.structs.drop r.source.structs.length).filter fun sd => !(namesInType (.struct sd.name)).any own.contains

/-- The declarations of the program `source` made ready, from `r` if that
helps. -/
def Ready.follow (r : Ready) (source : Program) : Ready :=
  let old := r.source
  let same := old.structs.length == source.structs.length && old.funs.length == source.funs.length &&
    (old.structs.zip source.structs).all (fun (a, b) => sameShape a b) &&
    (old.funs.zip source.funs).all (fun (a, b) => sameSignature a b) &&
    { old with structs := [], funs := [], order := [] } == { source with structs := [], funs := [], order := [] }
  if same then { r with source } else (r.grown source).getD (ready source (r.ownLibrary source))

/-- What inference makes of the function `fd` among the declarations of `r`
and the instances `insts` of generic functions, and those that its body
calls. Each round adds the ones that the round before found, up to `fuel`
times (`inferInstances`). -/
def Ready.withInstances (r : Ready) (fd : FunDecl) : Nat → List FunDecl → FunDecl × List FunDecl
  | fuel, insts =>
    let p := if insts.isEmpty then r.named else (Parse.withInstances r.named insts).indexed
    let q := borrowFun p (inferFun p { started := r.resolved } fd)
    match fuel with
    | 0 => (q, insts)
    | n + 1 =>
      let called := (programCallNames { structs := [], funs := [q] }).eraseDups.filter fun f =>
        !insts.any (·.name == f)
      match if p.generics.isEmpty then [] else called.filterMap (instanceOf r.named) with
      | [] => (q, insts)
      | more => r.withInstances fd n (insts ++ more)

/-- What inference makes of the function `fd`, which `loweredFun` gives, among
the declarations of `r`, and these with the types of tuples and the functions
of the prelude that `fd` needs. Each round declares what the round before
found, up to `fuel` times (`inferRounds`). -/
def Ready.rounds (fd : FunDecl) : Nat → Ready → FunDecl × Ready
  | 0, r => ((r.withInstances fd instanceRounds []).1, r)
  | fuel + 1, r =>
    let (q, insts) := r.withInstances fd instanceRounds []
    let found : Program := { structs := [], funs := q :: insts.map (FunDecl.collectionTypes r.named) }
    let next := declareTypes r.named r.base (programTuples found)
    let next := declarePicks r.named next (programCallNames found)
    if next.structs.length == r.base.structs.length && next.funs.length == r.base.funs.length then (q, r)
    else Ready.rounds fd fuel (r.declared next)

/-- Whether the calls in the function `fd` decide which copies of the declarations
of `r` there are (`declaresCopies`). -/
def Ready.needsCopies (r : Ready) (fd : FunDecl) : Bool :=
  r.copied || unpacksIn fd.body || r.origins.any (namedIn · fd.body)

/-- What inference makes of the function `fd`, as parsed, among the
declarations of `r`, and these with the declarations that it needs, for the
next function. What its calls that never return use is written out at the end,
as in the whole program (`withNever`). Where a parameter `*xs` may take arguments, the
whole program is inferred. Its function types stay as written. -/
def Ready.infer (r : Ready) (fd : FunDecl) : FunDecl × Ready :=
  if r.needsCopies fd then
    let raw := { r.raw with funs := r.raw.funs ++ [fd] }
    (withFunctionTypes raw (((inferRaw raw).funs.find? (·.name == fd.name)).getD fd), r) else
  let (q, r) := Ready.rounds (FunDecl.withTuples r.base (loweredFun r.raw fd)) roundLimit r
  (if r.named.structs.any (·.name == neverName) then neverFun r.named q else q, r)

end MojoGrimoire.Parse
