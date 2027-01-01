import MojoGrimoire.Parse.InferExpr
import MojoGrimoire.Check.Binding
import MojoGrimoire.Check.Quick.Overloads
import MojoGrimoire.Check.RivalInits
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

/-- The name `f` of a declaration or of an instance of one, with `rename` applied to
that of the declaration. -/
def onDeclared (rename : Name → Name) (f : Name) : Name :=
  match decodeInstance f with
  | some (g, args) => instanceName (rename g) args
  | none => rename f

/-- A declaration that a call may run, with its parameters as the call sees
them, each beside its type and convention. If one of them takes any number of
arguments, `copy` names the copy of the declaration for `n` (`withPacks`), and
`keyed` that for the names of the arguments of its `**k` (`withKeywords`). -/
structure Callee where
  cand : Candidate
  params : List (Param × Formal)
  copy : Name → Nat → Name := fun f n => onDeclared (packCopy · n) f
  keyed : Name → List Name → Name := fun f keys => onDeclared (keywordsCopy · keys) f
  /-- The number of arguments that `*xs` takes, once it is known. -/
  size : Option Nat := none
  /-- The number of arguments that `**k` takes, once it is known. -/
  keywords : Option Nat := none
  /-- Whether the first of `params` is the receiver of a method. -/
  receiver : Bool := false
  /-- The number of its parameters in brackets, and the names of its parameters
  that one of them gives the type (`Markers`). -/
  brackets : Nat := 0
  generic : List Name := []
  /-- The number of values in brackets that become others there (`Markers`). -/
  converted : Nat := 0
  /-- The names of its parameters of the type of a literal (`Markers`). -/
  literals : List Name := []
  /-- Whether it is what a call runs of several methods of its name, whose own
  name does not tell which: the default of a trait, or the one that a trait asks for. -/
  beside : Bool := false

/-- The argument `a` as it is given to the parameter `x` of `c`. -/
def Callee.argFor (c : Callee) (x : Name) (a : ResArg) : ResArg :=
  { a with inMemory := c.generic.contains x, asLiteral := c.literals.contains x }

/-- The declaration that a call whose arguments have the names `names` runs, if
it runs `c`: the copy that takes as many arguments for `*xs` as are left when
the parameters before it have theirs (#1917). The parameters of `c` may leave
out a receiver, which has no name in `names` then. -/
def Callee.spreadPack (c : Callee) (names : List (Option Name)) : Callee :=
  match c.params.findIdx? (·.2.kind == .variadic) with
  | none => c
  | some i =>
    let n := names.countP (·.isNone) - i
    let params := spreadFormals names c.params
    let all := c.cand.fd.params.flatMap fun p =>
      if isPack p.name then ((params.drop i).take n).map (·.1) else [p]
    { c with cand := { c.cand with name := c.copy c.cand.name n, fd := { c.cand.fd with params := all } }, params, size := some n }

/-- The declaration that a call whose arguments have the names `names` runs, if
it runs `c`: the copy for the arguments that its `**k` takes, or, for `**e`, the one that
takes a dictionary (#1917), and then that for those of `*xs` (`Callee.spreadPack`). -/
def Callee.spread (c : Callee) (names : List (Option Name)) : Callee :=
  match c.params.getLast?, c.cand.fd.params.getLast? with
  | some (_, ⟨_, .keywords, _⟩), some k =>
    let spare := spareKeywords (c.params.map (·.2)) names
    if spare.isEmpty && names.contains (some keywordsMark) then
      let k : Param × Formal := (k, ⟨keywordsMark, .keyword, none⟩)
      { c with params := c.params.dropLast ++ [k], keywords := some 1 }.spreadPack names
    else
      let params := spreadKeywords names c.params
      let slots := (params.drop (c.params.length - 1)).map (·.1)
      let cand := { c.cand with
        name := c.keyed c.cand.name spare, fd := { c.cand.fd with params := c.cand.fd.params.dropLast ++ slots } }
      { c with cand, params, keywords := some spare.length }.spreadPack names
  | _, _ => c.spreadPack names

/-- The parameters of `c`, each with what `filled` gives for it, in the order in
which a call converts and copies its arguments: those for `*xs` come before the
others (`MojoGrimoire.Core.packFirst`). -/
def Callee.packFirst (c : Callee) (filled : List (Option Nat)) : List ((Param × Formal) × Option Nat) :=
  Core.packFirst (·.1.1.name) c.receiver (c.params.zip filled)

/-- The parameters `ps` of the declaration that `key` names in
`Program.defaults`, each with what a call sees of it. The type of `**k: X` is that of
one of its values. -/
def formalParams (prog : Program) (key : Name) (ps : List Param) : List (Param × Formal) :=
  let m := (prog.markers.lookup key).getD {}
  let ps := m.pack.elim ps fun (i, _) => packWritten (·.name) i ps
  let ps := m.keywords.elim ps fun t => ps.dropLast ++ (ps.getLast?.map fun k => { k with ty := t }).toList
  (ps.filter (·.conv != .out)).zip (formals m ((prog.defaults.lookup key).getD []) ps)

/-- Whether the default value `e` is one that is inferred as an argument is: no
literal, and no `None`. -/
def computedValue : Expr → Bool
  | .int _ | .num _ | .bool _ | .str _ | .unary .neg (.int _) => false
  | .place (.var x) => x != "None"
  | _ => true

/-- Whether a call by position of one of the declarations `cs` must be bound
too: one has a parameter that such a call may not fill, or, among several,
one that it may leave out, or one whose default value is inferred as an
argument is (`computedValue`, #1689), or takes any number of arguments. So must one
of a declaration that others of its name stand beside (`Callee.beside`), and one with a
parameter of any type (`Callee.generic`). -/
def marked (cs : List Callee) : Bool :=
  cs.any fun c => c.beside || c.brackets > 0 || !c.generic.isEmpty || c.size.isSome || c.params.any fun (_, p) =>
    p.kind == .keyword || p.kind == .variadic || p.kind == .keywords || cs.length > 1 && p.default.isSome || p.default.any computedValue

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
    { cand := { c with implicit := m.implicit }, params := formalParams prog key c.fd.params, brackets := m.brackets, generic := m.generic, converted := m.converted, literals := m.literals, size := m.pack.map (·.2) }

/-- The declarations that a call of the method `m` of the struct `s` may
run, the receiver among their parameters. -/
def methodCallees (prog : Program) (s m : Name) : List Callee :=
  let cands : List Candidate := match methodCandidates prog (.struct s) m with
    | [] => ((findStruct prog s).bind fun sd =>
        (findMethod sd m).map fun fd => { name := m, fd, static := sd.statics.contains m }).toList
    | cs => cs
  let key (n : Name) := heldStruct s ++ "." ++ n
  cands.map fun c =>
    let pack := (prog.markers.lookup (key c.name)).bind (·.pack)
    { cand := c, params := formalParams prog (key c.name) c.fd.params, receiver := !c.static, size := pack.map (·.2)
      beside := cands.length == 1 && (overloadIndex c.name).any (· != 0) }

/-- The declarations that a call of the method `m` of the struct `s` may
run, where `views` gives the archetypes that `s` stands for, if any: the
one that meets each requirement of an archetype, with the names of the
archetype's parameters. A view may name the one that meets a requirement itself
(`metView`). A case of an `enum` is a value and runs none (`calledCase`, #1810). -/
def viewCallees (prog : Program) (views : List (Name × Name)) (s m : Name) : List Callee :=
  if (caseOfEnum prog (.struct s) m).isSome then [] else
  let cs := methodCallees prog s m
  let seenAs (c : Callee) (fs : List (Param × Formal)) : Callee :=
    { c with beside := c.beside || cs.length > 1, params := (c.params.zip fs).map fun ((p, _), (_, f)) => (p, f) }
  let met := (views.filter (·.1 == s)).flatMap fun (_, a) => match metParts? a with
    | some (g, key, names) => (cs.filter (·.cand.name == g)).map fun c =>
        let ps := c.cand.fd.params
        if ps.length != names.length then c else
          seenAs c (formalParams prog key ((ps.zip names).map fun (p, x) => { p with name := x }))
    | none => (methodCallees prog a m).filterMap fun r =>
        let req := { r.cand.fd with name := baseName r.cand.fd.name }
        let fitting := cs.filter fun c => fitsRequirement prog a s req c.cand.fd
        (fitting.find? (fun c => prog.isWitness (s ++ "." ++ c.cand.name)) <|> fitting.head?).map (seenAs · r.params)
  -- Two traits may ask for the same method.
  let met := met.zipIdx.filterMap fun (c, i) => if (met.take i).any (·.cand.name == c.cand.name) then none else some c
  if met.isEmpty then cs else met

/-- The declarations `cs` of a method as a call through a value sees them: the
receiver is no argument, but a static method has none (#1819). -/
def throughValue (cs : List Callee) : List Callee :=
  cs.map fun c => if c.cand.static then c else { c with params := c.params.drop 1, receiver := false }

/-- Whether finding the place `p` runs nothing: it holds no subscript, no call and no
transfer, which reads what it names. -/
def foundFreely : Place → Bool
  | .var _ => true
  | .field p _ => foundFreely p
  | .index .. | .deref .. | .transferred _ => false

/-- Whether a call through the value at `p` that names no parameter must be bound to the callee `c`: that is a static
method, or it may leave out an argument, where the value is found by a call or a subscript, which runs once. -/
def Callee.bindsThrough (p : Place) (c : Callee) : Bool :=
  c.cand.static || !foundFreely p && c.params.any (·.2.default.isSome)

/-- Whether the callees `cs` are one static method that a call which names no parameter needs no binding for. -/
def loneStatic (cs : List Callee) : Bool := !marked cs && cs.length == 1 && cs.all (·.cand.static)

/-- The initializers that a construction of the struct `sd` may run
(`initCandidates`): its own, and the one that `@fieldwise_init` synthesizes,
whose parameters have the names of the fields. Beside an initializer that takes more than the
value that it copies or moves stands the one that copies or moves alone (`rivalParam?`). -/
def initCallees (prog : Program) (sd : StructDecl) : List Callee :=
  let written := sd.earlierInits ++ sd.init.toList
  let own := (initCandidates prog sd).zipIdx.map fun (c, i) => {
    cand := c
    copy := fun f n => initCopy sd sd.name ((overloadIndex f).getD 0) n
    keyed := fun f keys => initCopy sd sd.name ((overloadIndex f).getD 0) (keysNumber keys)
    size := ((prog.markers.lookup (overloadName (sd.name ++ ".__init__") i)).bind (·.pack)).map (·.2)
    params := match written[i]? with
      | some fd => formalParams prog (overloadName (sd.name ++ ".__init__") i) fd.params
      | none => formalParams prog "" c.fd.params }
  own ++ ["copy", "move"].filterMap fun x => (rivalParam? prog sd x).map fun p =>
    { cand := { name := sd.name, fd := ⟨sd.name, [p], .struct sd.name, [], none, false⟩ }, params := [(p, ⟨x, .keyword, none⟩)] }

/-- The parameters of a value of a function type, as a call sees them. A default value that the
type keeps by its declaration (`keptDefault`) is the one written there. -/
def valueFormals (prog : Program) (ps : FnParams) : List (Param × Formal) :=
  (fnParamList ps).zip <| ps.formals.map fun p =>
    match p.default.bind keptDefault? with
    | some (key, x) => { p with default := ((prog.defaults.lookup key).bind (·.lookup x)).or p.default }
    | none => p

/-- The parameters of the function type that the field `m` of a value of the
type `t` holds, if it holds one. -/
def fieldFormals (prog : Program) (t : Ty) (m : Name) : List (Param × Formal) :=
  match (fieldOf prog t m).toOption with
  | some (.fn ps _ _) => valueFormals prog ps
  | _ => []

/-- Whether a call of a value whose parameters are `ps` must be bound, though
its `n` arguments are given by position: some parameter takes only its name,
or is left its default value. -/
def bindsValue (ps : List (Param × Formal)) (n : Nat) : Bool :=
  ps.any fun (_, p) => p.kind == .keyword || p.default.isSome && n < ps.length

end MojoGrimoire.Parse
