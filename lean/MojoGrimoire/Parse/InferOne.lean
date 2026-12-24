import MojoGrimoire.Parse.Infer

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

/-- The declarations of the program `raw`, as parsed, which hold no bodies,
as the inference of another function needs them: `base` has the types of
tuples and the functions of the prelude declared that the functions inferred
so far use, `named` has the names and the methods that inference gives them
(`supplied`), and `resolved` are the structs that they resolve in their
order. -/
structure Ready where
  raw : Program
  base : Program
  named : Program
  resolved : List Name

/-- The signatures that inference gives the declarations of the program
`prog`, with no bodies. -/
def inferredSignatures (prog : Program) : Program :=
  let p := supplied prog
  let signature (fd : FunDecl) : FunDecl := { FunDecl.collectionTypes p fd with body := [] }
  { p with
    funs := p.funs.map signature
    structs := p.structs.map fun sd =>
      { sd with init := sd.init.map signature, deinit := none, methods := sd.methods.map signature } }

/-- The program `raw` made ready, where `base` declares some of the types and
functions that it needs: those that the signatures need join them. -/
def Ready.of (raw base : Program) : Ready :=
  let base := (inferRounds inferredSignatures base roundLimit).1
  let named := supplied base
  { raw, base, named, resolved := resolvedInOrder named }

/-- The declarations of the program `raw`, as parsed, made ready. -/
def ready (raw : Program) : Ready := Ready.of raw (writtenTuples (lowered raw))

/-- What inference makes of the function `fd` among the declarations of `r`
and the instances `insts` of generic functions, and those that its body
calls. Each round adds the ones that the round before found, up to `fuel`
times (`inferInstances`). -/
def Ready.withInstances (r : Ready) (fd : FunDecl) : Nat → List FunDecl → FunDecl × List FunDecl
  | fuel, insts =>
    let p := Parse.withInstances r.named insts
    let q := borrowFun p (inferFun p r.resolved fd)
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
    let next := (programCallNames found).foldl (declarePick r.named) next
    if next.structs.length == r.base.structs.length && next.funs.length == r.base.funs.length then (q, r)
    else Ready.rounds fd fuel (Ready.of r.raw next)

/-- Whether the calls in the function `fd` decide which copies of the declarations
of the program `prog` there are (`withPacks`, `withKeywords`, #1917). -/
def needsCopies (prog : Program) (fd : FunDecl) : Bool :=
  !(packDecls prog).isEmpty || !(keywordDecls prog).isEmpty || (Stmt.blockCallShapes fd.body).any (·.1 == unpackCall)

/-- What inference makes of the function `fd`, as parsed, among the
declarations of `r`, and these with the declarations that it needs, for the
next function. What its calls that never return use is written out at the end,
as in the whole program (`withNever`). Where a parameter `*xs` may take arguments, the
whole program is inferred. Its function types stay as written. -/
def Ready.infer (r : Ready) (fd : FunDecl) : FunDecl × Ready :=
  if needsCopies r.raw fd then
    let raw := { r.raw with funs := r.raw.funs ++ [fd] }
    (withFunctionTypes raw (((inferRaw raw).funs.find? (·.name == fd.name)).getD fd), r) else
  let (q, r) := Ready.rounds (FunDecl.withTuples r.base (loweredFun r.raw fd)) roundLimit r
  (if r.named.structs.any (·.name == neverName) then neverFun r.named q else q, r)

end MojoGrimoire.Parse
