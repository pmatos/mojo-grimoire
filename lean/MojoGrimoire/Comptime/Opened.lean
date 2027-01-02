import MojoGrimoire.Comptime.AddedInits
import MojoGrimoire.Comptime.LiteralParams
import MojoGrimoire.Core.StaticTuple

/-!
Open types where a type is inferred (#2052): the type of an argument, and of
a parameter in brackets.

`P[3, _]`, or `P` alone, leaves parameters open. As the type of an argument
each of these is a parameter of the function too, which only the arguments
give. So the function has it under a name that no program can write, and
the type names it: `P[3, _]` becomes `P[3, _][b=_0_b]`. Inside another type
only brackets leave a parameter open: `List[P]` is no type
(`tests/sweep/open-types/README.md`).
-/

namespace MojoGrimoire.Comptime

open MojoGrimoire.Core MojoGrimoire.Check MojoGrimoire.Parse

/-- The text `s` of a name as the part before the brackets that end it, and
those, each with its arguments. -/
def splitText (s : Name) : Name × List (List BracketArg) :=
  match nameParts s with
  | none => (s, [])
  | some (h, parts) =>
    let members := parts.takeWhile fun | .member _ => true | _ => false
    let rest := parts.drop members.length
    let lists := rest.filterMap fun | .brackets args => some args | _ => none
    if lists.length < rest.length then (s, []) else
      (members.foldl (fun h m => match m with | .member x => h ++ "." ++ x | _ => h) h, lists)

/-- The type that the value `e` of a constant is written as, when it is
written as one. -/
def writtenType? : Expr → Option Ty
  | .place (.var s) => some (.struct s)
  | .place (.index (.var "List") (.list t [])) => some (.list t)
  | .place (.index (.var g) i) => some (.struct s!"{g}[{Print.exprText 0 i}]")
  | .method (.var g) "__getitem__" [] => some (.struct (g ++ "[]"))
  | .call "$type" [.list t []] => some t
  | _ => none

/-- The constant that the name `x` is, in the struct `owner` or in none. -/
def constantNamed? (p : Program) (owner : Option Name) (x : Name) : Option CtConst :=
  match x.dropPrefix? "Self." with
  | some k => p.constants.find? fun c => c.owner.isSome && c.owner == owner && c.name == k.toString
  | none => p.constants.find? fun c => c.owner.isNone && c.name == x

/-- The parameters of the declaration that the type named `s` is of, and those
of them that `s` leaves open, where the struct `owner` is around it. -/
def opensIn (p : Program) (owner : Option Name) : Nat → Name → Option (List CtParam × List CtParam)
  | 0, _ => none
  | n + 1, s => do
    let (h, lists) := splitText s
    let (all, first) ← match p.structs.find? fun sd => sd.name == h && !sd.trait with
      | some _ => (signature? p h).map fun sig => (sig.params, sig.params)
      | none => do
        let c ← constantNamed? p owner h
        if !c.sig.params.isEmpty then pure (c.sig.params, c.sig.params) else
          let .struct t ← c.value >>= writtenType? | none
          opensIn p owner n t
    pure (all, lists.foldl (init := first) fun ps args =>
      let open_ := leftOpen ps args
      ps.filter (open_.contains ·.name))

/-- The text `s` with each of its words `x` replaced by `f x`. -/
def renamedWords (f : String → String) (s : String) : String :=
  let (done, last) := s.toList.foldl (init := ("", "")) fun (done, w) c =>
    if isWordPart c then (done, w.push c) else (done ++ (if w.isEmpty then "" else f w) ++ c.toString, "")
  done ++ (if last.isEmpty then "" else f last)

/-- The type `t`, whose names are renamed by `f`. -/
def renamedTy (f : String → String) : Ty → Ty
  | .struct s => .struct (renamedWords f s)
  | .list t => .list (renamedTy f t)
  | .array t n => .array (renamedTy f t) n
  | t => t

/-- The generic types of the library that may leave parameters open, with
their parameters: the traits that bound a type, or the type of a value. -/
def openLibrary : List (Name × List (Name × List Name)) :=
  let any := ["AnyType"]
  let element := ["Movable", "Equatable", "Hashable"]
  let key := ["Copyable", "Deinitable", "Equatable", "Hashable"]
  [("List", [("T", any)]), ("Optional", [("T", any)]), ("Set", [("T", element)]),
    ("Dict", [("K", element), ("V", ["Movable"])]), ("Array", [("T", any), ("length", ["Int"])]),
    ("SIMD", [("dtype", ["DType"]), ("length", ["SIMDLength"])]), ("Scalar", [("dtype", ["DType"])]),
    ("StaticTuple", [("T", ["ImplicitlyCopyable", "RegisterPassable", "Deinitable"]), ("size", ["Int"])]), ("IndexList", [("size", ["Int"])]),
    ("BitSet", [("size", ["Int"])]), ("Counter", [("V", key)]), ("Deque", [("ElementType", ["Movable"])]),
    ("LinkedList", [("ElementType", ["Movable"])]), ("BinaryHeap", [("T", ["Comparable", "Copyable", "Deinitable"])]),
    ("DictKeyError", [("K", key)]), ("EmptyOptionalError", [("T", ["AnyType"])]),
    (hashBuilder, [("H", ["Defaultable", "Hasher", "Deinitable"])]),
    ("Atomic", [("T", ["Copyable", "Deinitable"])]), (sharedOwner, [("T", any)]), (singleOwner, [("T", any)]),
    (maybeOwner, [("T", [])])]

/-- The generic types of the library with a number among their parameters:
where that is open, the type is written as its text. -/
def countedLibrary : List Name := ["Array", "SIMD", "Scalar", "StaticTuple", "IndexList", "BitSet"]

/-- The generic types of the library with one more parameter that has a default
value, such as the hasher of a `Dict`: a type that leaves them out, or has `...`,
leaves that open too, but `Dict[_, _]` does not. -/
def defaultedLibrary : List Name := ["Set", "Dict", "Counter", "IndexList"]

/-- The parameters of the generic type `g` of the library, if the program `p`
declares nothing of its name, and imports it when it is an owner of memory or an `Atomic`. -/
def libraryParams? (p : Program) (g : Name) : Option (List CtParam) := do
  guard (!(g == "Atomic" || importedOwners.contains g) || p.imported.contains g)
  guard !(p.structs.any (·.name == g) || p.constants.any fun c => c.owner.isNone && c.name == g)
  pure ((← openLibrary.lookup g).map fun (x, bounds) => { name := x, bounds })

/-- Whether the arguments `args` of the type `h` name the type of the numbers of a
list of indices. -/
def namesIndexType (h : Name) (args : List BracketArg) : Bool :=
  h == "IndexList" && args.length == 2 && args.any (·.1 == some "element_type")

/-- Whether the arguments `args` of the generic type `g` of the library leave a
parameter open, or name one. -/
def opensLibrary (p : Program) (g : Name) (args : List BracketArg) : Bool :=
  !namesIndexType g args && (libraryParams? p g).any fun ps => !isSimdName g && args.length < ps.length || args.any fun a => isOpen a || a.1.isSome

/-- The generic type `g` of the library with the arguments `args`. -/
def libraryTy (g : Name) (args : List Ty) : Ty :=
  match g, args with
  | "List", [t] => .list t
  | _, _ => appliedTy g args

/-- The generic type of the library that `t` leaves parameters of open, with its
arguments: `_` stands for each that is open. -/
def openApplied? : Ty → Option (Name × List BracketArg)
  | .list (.struct "_") => some ("List", [(none, .place (.var "_"))])
  | .fn ps r _ => do
    let g ← appliedGeneric? r
    let ts := ps.toList.map (·.2.2)
    guard (ts.contains (.struct "_") && (openLibrary.lookup g).isSome)
    pure (g, ts.map fun t => (none, if t == .struct "_" then .place (.var "_") else ((typeNumber? t).map (.int ·)).getD (typeValue t)))
  | _ => none

/-- The type `t` with a name, which `pre` begins, for each parameter that it
leaves open, and these as parameters that only arguments give. `top` tells
whether `t` stands in no other type, and `owner` is the struct around it. -/
def openTy (p : Program) (owner : Option Name) : Nat → Bool → String → Ty → Ty × List CtParam
  | 0, _, _, t => (t, [])
  | n + 1, top, pre, t =>
    let inner (g : Option Name) (i : Nat) (t : Ty) : Ty × List CtParam :=
      let bound := ((g.bind (openLibrary.lookup ·)).bind (·[i]?)).getD ("T", ["AnyType"])
      if t == .struct "_" then
        let x := s!"{pre}_{i}"
        (.struct x, [{ kind := .inferred, name := x, bounds := bound.2 }])
      else
        let (u, qs) := openTy p owner n false s!"{pre}_{i}" t
        -- An optional value can only do what its own value can.
        let held := match t with | .fn _ r _ => appliedGeneric? r == some "Optional" | _ => false
        (u, if held then qs.map fun q => if q.bounds == ["AnyType"] then { q with bounds := bound.2 } else q else qs)
    -- `Tuple` alone takes any types, and so does `Variant`.
    if let some g := packedGenerics.find? fun g => top && t == .struct g && !p.structs.any (·.name == g) then
      (appliedTy g [packTy (pre ++ "_Ts")], [{ kind := .variadic, name := pre ++ "_Ts", bounds := ["Movable"] }]) else
    match t with
    | .list u => let (u, qs) := inner (some "List") 0 u; (.list u, qs)
    | .array u k => let (u, qs) := inner none 0 u; (.array u k, qs)
    | .fn ps r e =>
      match appliedGeneric? r with
      | none => (t, [])
      | some g =>
        -- What a tuple type names is not left open one by one.
        if g == "Tuple" && ps.toList.any (·.2.2 == .struct "_") then (t, []) else
        let parts := ps.toList.zipIdx.map fun ((x, c, u), i) => ((x, c, (inner (some g) i u).1), (inner (some g) i u).2)
        (.fn (.ofList (parts.map (·.1))) r e, parts.flatMap (·.2))
    | .struct s =>
      let (s, os) := heldParts s
      if let (true, some l) := (top, literalsIn? p (.struct s)) then
        let x := literalSlot pre
        (literalApplied l x, [{ kind := .inferred, name := x, bounds := [l] }])
      else
      -- The origins that the type names stay in it.
      let kept : Ty × List CtParam → Ty × List CtParam
        | (.struct x, qs) => (.struct (if os.isEmpty then x else heldName x os), qs)
        | r => r
      let t : Ty := if os.isEmpty then t else .struct s
      kept <| match someBounds? s with
      | some bounds =>
        if top then (.struct s!"{pre}_Some", [{ kind := .inferred, name := s!"{pre}_Some", bounds }]) else (t, [])
      | none =>
        let (h, lists) := splitText s
        -- A constant alone is what it stands for.
        let named := (constantNamed? p owner h).filter fun c => top && lists.isEmpty && c.sig.params.isEmpty
        if let some u := (named.bind (·.value)).bind writtenType? then openTy p owner n top pre u else
        let library := (libraryParams? p h).filter fun _ => (top && lists.isEmpty) || lists.length == 1
        if let some ps := library then
          let args := lists.headD [(none, .place (.var "..."))]
          let end_ := if defaultedLibrary.contains h && args.any (·.2 == .place (.var "...")) then "__" else ""
          match assignArgs h ps args with
          | .error _ => (t, [])
          | .ok given =>
            -- Only `_` or `...` leaves the number of lanes open beside their type.
            if isSimdName h && args.length < ps.length && !args.any isRest then (t, []) else
            let parts := given.zipIdx.map fun ((q, es), i) => match es.head? with
              | none =>
                let x := s!"{pre}_{q.name}{end_}"
                (x, [{ q with name := x, kind := .inferred }])
              | some e => match writtenType? e with
                | some u =>
                  let (u, qs) := openTy p owner n false s!"{pre}_{i}" u
                  (if qs.isEmpty then Print.exprText 0 e else Print.tyText u, qs)
                | none => (Print.exprText 0 e, [])
            let qs := parts.flatMap (·.2)
            if qs.isEmpty then (t, []) else
            if countedLibrary.contains h then (.struct s!"{h}[{", ".intercalate (parts.map (·.1))}]", qs) else
              (libraryTy h (parts.map fun (s, _) => (preludeType? s).getD (.struct s)), qs)
        else
        match opensIn p owner 100 s with
        | some (all, open_) =>
          if !open_.isEmpty && (top || !lists.isEmpty) then
            let name (x : Name) := s!"{pre}_{x}"
            let new (x : Name) : Name :=
              if open_.any (·.name == x) then name x else if all.any (·.name == x) then s ++ "." ++ x else x
            let ps := open_.map fun q =>
              { q with name := name q.name, kind := if q.kind == .variadic then .variadic else .inferred, default := none, bounds := q.bounds.map (renamedWords new), ty := renamedTy new q.ty }
            -- One that takes any number of values has no name in brackets, and those before it are not named.
            let many := open_.any (·.kind == .variadic)
            let (one, plain) := open_.partition fun q => !many || ![.variadic, .either].contains q.kind
            let texts := plain.map (fun q => (if q.kind == .variadic then "*" else "") ++ name q.name) ++ one.map fun q => q.name ++ "=" ++ name q.name
            (.struct (s ++ "[" ++ ", ".intercalate texts ++ "]"), ps)
          else match lists with
            | [args] =>
              let parts := args.zipIdx.map fun ((x, e), i) =>
                let (text, qs) := match writtenType? e with
                  | some u => let (u', qs) := openTy p owner n false s!"{pre}_{i}" u
                              (if qs.isEmpty then Print.exprText 0 e else Print.tyText u', qs)
                  | none => (Print.exprText 0 e, [])
                (x.elim "" (· ++ "=") ++ text, qs)
              if parts.all (·.2.isEmpty) then (t, []) else
                (.struct (h ++ "[" ++ ", ".intercalate (parts.map (·.1)) ++ "]"), parts.flatMap (·.2))
            | _ => (t, [])
        | none => (t, [])
    | t => (t, [])

/-- Whether a type is one of the parameters in brackets `ps`, which hides
whatever the file or the library declares under its name, and so leaves nothing open. -/
def isParamOf (ps : List CtParam) : Ty → Bool
  | .struct s => ps.any (·.name == (heldParts s).1)
  | _ => false

/-- The signature `sig` where the types of parameters in brackets leave
parameters open: these are parameters too then, which only the values of the
others give. -/
def openedSig (p : Program) (owner : Option Name) (sig : CtSig) : CtSig :=
  { sig with params := sig.params.zipIdx.flatMap fun (q, k) =>
      let t : Ty := match q.bounds with
        | [b] =>
          let opens := (opensIn p owner 100 b).isSome || (libraryParams? p b).isSome
          if opens && !isParamOf sig.params (.struct b) then .struct b else .unknown
        | _ => q.ty
      let (ty, qs) := openTy p owner 100 true s!"_{k}p" t
      if qs.isEmpty then [q] else qs ++ [{ q with bounds := [], ty }] }

/-- What the structs that the type `t` of an argument names ask of their parameters, where `t` leaves some open: a value
that is passed has met it, so the function may rely on it (#2504). -/
def openedClaims (p : Program) (t : Ty) : List Expr :=
  (Ty.structNames t).flatMap fun s => ((do
    let (g, lists) ← nameParts s
    guard (lists.all (· matches .brackets _))
    let sig ← signature? p g
    -- The parameters that `t` leaves open come by name, after its own brackets.
    let given := lists.flatMap fun | .brackets args => args.zipIdx.filterMap (fun ((x, e), i) =>
        if e == .place (.var "_") || e == .place (.var "...") then none else (x.or ((sig.params[i]?).map (·.name))).map (·, e)) | _ => []
    guard (sig.params.all fun q => (given.lookup q.name).isSome)
    pure (sig.claims.map (Parse.Expr.mapIn id fun
      | .place (.var x) => (given.lookup x).getD (.place (.var x))
      | e => e))) : Option (List Expr)).getD []

/-- The function `fd` with the signature `sig`, where the types of its
arguments, and of its parameters in brackets, leave parameters open: these
are parameters of `fd` then, which only its arguments give. So is the type
of an argument declared `Some[K]`. A number tells apart those of each. One that a
function type bounds comes after the parameters of `fd`, which that type may name. -/
def openedParams (p : Program) (owner : Option Name) (fd : FunDecl) (sig : CtSig) : FunDecl × CtSig :=
  let args := fd.params.zipIdx.map fun (a, k) =>
    let (ty, qs) := if isParamOf sig.params a.ty then (a.ty, []) else openTy p owner 100 true s!"_{k}" a.ty
    (if qs.isEmpty then a else { a with ty }, qs, if qs.isEmpty then [] else openedClaims p ty)
  let (last, first) := (args.flatMap (·.2.1)).partition (·.bounds.any fun k => isFunctionTrait k || isOpenFunction k)
  ({ fd with params := args.map (·.1) }, { sig with
    params := first ++ (openedSig p owner sig).params ++ last, claims := sig.claims ++ args.flatMap (·.2.2) })

/-- The declarations `fds` of the struct `owner`, or of the file, with the
parameters that `openedParams` finds, and the new signatures. The receiver of
a method is of its own struct. -/
def openedDecls (p : Program) (owner : Option Name) (fds : List FunDecl) :
    List FunDecl × List (Name × CtSig) :=
  let step (acc : List FunDecl × List (Name × CtSig)) (fd : FunDecl) : List FunDecl × List (Name × CtSig) :=
    let key := signatureKey owner fd.name (acc.1.countP fun (g : FunDecl) => g.name == fd.name)
    let (self, others) := fd.params.partition fun (a : Param) => a.name == "self"
    let sig := (signature? p key).getD {}
    let (fd', sig') := openedParams p owner { fd with params := others } sig
    if sig' == sig then (acc.1 ++ [fd], acc.2)
    else (acc.1 ++ [{ fd' with params := self ++ fd'.params }], acc.2 ++ [(key, sig')])
  fds.foldl step ([], [])

/-- Whether a function or a method of the program has an argument whose type
leaves parameters open. -/
def takesOpen (p : Program) : Bool :=
  !(openedDecls p none p.funs).2.isEmpty ||
    p.structs.any fun sd => !(openedDecls p (some sd.name) sd.methods).2.isEmpty ||
      !sd.trait && !(openedDecls p (some sd.name) (writtenInits sd)).2.isEmpty

/-- The program with the parameters that `openedDecls` finds. -/
def withOpened (p : Program) : Program :=
  let own (s : Name) (sig : CtSig) := if p.structs.any (·.name == s) then openedSig p none sig else sig
  let p := { p with
    signatures := p.signatures.map fun (s, sig) => (s, own s sig)
    constants := p.constants.map fun c => { c with sig := openedSig p c.owner c.sig } }
  let (funs, new) := openedDecls p none p.funs
  p.structs.foldl (init := { p with funs, structs := [], signatures := new ++ p.signatures })
    fun (q : Program) (sd : StructDecl) =>
      let (methods, new) := openedDecls p (some sd.name) sd.methods
      let (inits, more) := if sd.trait then ([], []) else openedDecls p (some sd.name) (writtenInits sd)
      let made := { sd with methods }
      { q with structs := q.structs ++ [if sd.trait then made else withWrittenInits made inits]
               signatures := more ++ new ++ q.signatures }

/-- The parameter that the name `x` in the type of an argument is: `n`, or
`Self.n` in a struct. -/
def paramName (x : Name) : Name := ((x.dropPrefix? "Self.").map (·.toString)).getD x

/-- The parameter that an argument in brackets names, by itself or as a member of `Self`. -/
def ownParam? : Expr → Option Name
  | .place (.var x) => some (paramName x)
  | .place (.field (.var "Self") x) => some x
  | _ => none

/-- The values of the parameters in brackets of the struct that `names` have as `Self`, each as `Self.x`. -/
def selfParameters (st : State) (names : List (Name × Meaning)) : List (Name × Meaning) :=
  match names.lookup "Self" with
  | some (.type (.struct i)) => ((st.structs.lookup (heldStruct i)).elim [] (·.2)).map fun (x, m) => ("Self." ++ x, m)
  | _ => []

end MojoGrimoire.Comptime
