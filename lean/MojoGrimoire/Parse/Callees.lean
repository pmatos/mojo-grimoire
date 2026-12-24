import MojoGrimoire.Parse.InferExpr
import MojoGrimoire.Check.Binding
import MojoGrimoire.Check.Quick.Overloads
import MojoGrimoire.Check.TraitDecls

/-!
The declarations that a call may run, each with the names of its parameters
(#1740).

The names come from the declaration that the call sees: a function's or a
method's own, the fields' of a fieldwise initializer, and those of a
trait's method when the call is on an archetype.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- A declaration that a call may run, with its parameters as the call sees
them, each beside its type and convention. If one of them takes any number of
arguments, `copy` names the copy of the declaration for `n` (`withPacks`). -/
structure Callee where
  cand : Candidate
  params : List (Param × Formal)
  copy : Nat → Name := fun n => match decodeInstance cand.name with
    | some (g, args) => instanceName (packCopy g n) args
    | none => packCopy cand.name n
  /-- The number of arguments that `*xs` takes, once it is known. -/
  size : Option Nat := none
  /-- Whether the first of `params` is the receiver of a method. -/
  receiver : Bool := false
  /-- The number of its parameters in brackets, and the names of its parameters
  that one of them gives the type (`Markers`). -/
  brackets : Nat := 0
  generic : List Name := []

/-- The declaration that a call whose arguments have the names `names` runs, if
it runs `c`: the copy that takes as many arguments for `*xs` as are left when
the parameters before it have theirs (#1917). The parameters of `c` may leave
out a receiver, which has no name in `names` then. -/
def Callee.spread (c : Callee) (names : List (Option Name)) : Callee :=
  match c.params.findIdx? (·.2.kind == .variadic) with
  | none => c
  | some i =>
    let n := names.countP (·.isNone) - i
    let params := spreadFormals names c.params
    let all := c.cand.fd.params.flatMap fun p =>
      if isPack p.name then ((params.drop i).take n).map (·.1) else [p]
    { c with cand := { c.cand with name := c.copy n, fd := { c.cand.fd with params := all } }, params, size := some n }

/-- The parameters of `c`, each with what `filled` gives for it, in the order in
which a call converts and copies its arguments: those for `*xs` come before the
others (`MojoGrimoire.Core.packFirst`). -/
def Callee.packFirst (c : Callee) (filled : List (Option Nat)) : List ((Param × Formal) × Option Nat) :=
  Core.packFirst (·.1.1.name) c.receiver (c.params.zip filled)

/-- The parameters `ps` of the declaration that `key` names in
`Program.defaults`, each with what a call sees of it. -/
def formalParams (prog : Program) (key : Name) (ps : List Param) : List (Param × Formal) :=
  (ps.filter (·.conv != .out)).zip
    (formals ((prog.markers.lookup key).getD {}) ((prog.defaults.lookup key).getD []) ps)

/-- Whether the default value `e` is one that is inferred as an argument is: no
literal, and no `None`. -/
def computedValue : Expr → Bool
  | .int _ | .num _ | .bool _ | .str _ | .unary .neg (.int _) => false
  | .place (.var x) => x != "None"
  | _ => true

/-- Whether a call by position of one of the declarations `cs` must be bound
too: one has a parameter that such a call may not fill, or, among several,
one that it may leave out, or one whose default value is inferred as an
argument is (`computedValue`, #1689). -/
def marked (cs : List Callee) : Bool :=
  cs.any fun c => c.brackets > 0 || c.params.any fun (_, p) =>
    p.kind == .keyword || p.kind == .variadic || cs.length > 1 && p.default.isSome || p.default.any computedValue

/-- The declarations that a call of the free function `f` may run. -/
def funCallees (prog : Program) (f : Name) : List Callee :=
  let cands : List Candidate := match funCandidates prog f with
    | [] =>
      let g := (decodeInstance f).elim f (·.1)
      ((findFun prog g).map fun fd => { name := f, fd }).toList
    | cs => cs
  cands.map fun c =>
    let key := (decodeInstance c.name).elim c.name (·.1)
    let m := (prog.markers.lookup key).getD {}
    { cand := c, params := formalParams prog key c.fd.params, brackets := m.brackets, generic := m.generic }

/-- The declarations that a call of the method `m` of the struct `s` may
run, the receiver among their parameters. -/
def methodCallees (prog : Program) (s m : Name) : List Callee :=
  let cands : List Candidate := match methodCandidates prog (.struct s) m with
    | [] => ((findStruct prog s).bind fun sd =>
        (findMethod sd m).map fun fd => { name := m, fd, static := sd.statics.contains m }).toList
    | cs => cs
  let key (n : Name) := s ++ "." ++ n
  cands.map fun c => { cand := c, params := formalParams prog (key c.name) c.fd.params, receiver := !c.static }

/-- The declarations that a call of the method `m` of the struct `s` may
run, where `views` gives the archetype that `s` stands for, if any: the
one that meets the archetype's requirement, with the names of the
archetype's parameters. -/
def viewCallees (prog : Program) (views : List (Name × Name)) (s m : Name) : List Callee :=
  let cs := methodCallees prog s m
  match (views.lookup s).map fun a => (a, methodCallees prog a m) with
  | some (a, [r]) =>
    match cs.find? fun c => c.cand.static == r.cand.static && fitsRequirement prog a s r.cand.fd c.cand.fd with
    | some c => [{ c with params := (c.params.zip r.params).map fun ((p, _), (_, f)) => (p, f) }]
    | none => cs
  | _ => cs

/-- The declarations `cs` of a method as a call through a value sees them: the
receiver is no argument, but a static method has none (#1819). -/
def throughValue (cs : List Callee) : List Callee :=
  cs.map fun c => if c.cand.static then c else { c with params := c.params.drop 1, receiver := false }

/-- Whether finding the place `p` runs nothing: it holds no subscript and no
call. -/
def foundFreely : Place → Bool
  | .var _ => true
  | .field p _ | .transferred p => foundFreely p
  | .index .. | .deref .. => false

/-- The initializers that a construction of the struct `sd` may run
(`initCandidates`): its own, and the one that `@fieldwise_init` synthesizes,
whose parameters have the names of the fields. -/
def initCallees (prog : Program) (sd : StructDecl) : List Callee :=
  let written := sd.earlierInits ++ sd.init.toList
  (initCandidates prog sd).zipIdx.map fun (c, i) => {
    cand := c
    copy := initCopy sd sd.name ((overloadIndex c.name).getD 0)
    params := match written[i]? with
      | some fd => formalParams prog (overloadName (sd.name ++ ".__init__") i) fd.params
      | none => formalParams prog "" c.fd.params }

end MojoGrimoire.Parse
