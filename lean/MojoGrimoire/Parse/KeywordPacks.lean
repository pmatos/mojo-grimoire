import MojoGrimoire.Parse.Packs

/-!
Functions that take the arguments given by other names, `def f(var **k: X)` (#1917).

`k` is a dictionary from the names to the values, `StringDict[X]`. So the declaration
becomes one with a parameter of that type, which `f(**d^)` calls. A call that gives
arguments for `**k` evaluates them in the order of the text and converts them as other
arguments. It runs a copy of the declaration (`keywordsCopy`) that has a parameter for
each of them, and that begins by moving them into a dictionary `k` of its own, an empty
one if there are none.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The type of `k` for the parameter `var **k: t`: a parameter without a type has none. -/
def keywordsTy (t : Ty) : Ty := if t == .unknown then t else .struct (appliedName "StringDict" [Print.tyText t])

/-- The parameter `**k` of the function `fd`, which is the last. -/
def keywordsParam? (fd : FunDecl) : Option Param := fd.params.getLast?.filter fun p => (keywordsOf? p.name).isSome

/-- The place `p` where `k` is the dictionary of the arguments, whose field `_dict` is the dictionary that it
wraps: they hold the same pairs, so `k` stands for both. -/
def wrappedPlace (k : Name) : Place → Place
  | .field (.var x) f => if x == k && f == "_dict" then .var k else .field (.var x) f
  | .field p f => .field (wrappedPlace k p) f
  | .index p i => .index (wrappedPlace k p) i
  | .transferred p => .transferred (wrappedPlace k p)
  | p => p

/-- The body `ss` of a function whose arguments by other names are the dictionary `k`: its field `_dict`
(`wrappedPlace`), and its method `_insert`, which stores as `k[x] = v` does. -/
def wrappedUses (k : Name) (ss : List Stmt) : List Stmt :=
  Stmt.blockMapIn id (fun
    | .place p => .place (wrappedPlace k p)
    | .copy p => .copy (wrappedPlace k p)
    | .transfer p => .transfer (wrappedPlace k p)
    | .method p m args =>
      let p := wrappedPlace k p
      .method p (if p == .var k && m == "_insert" then "__setitem__" else m) args
    | e => e) (targets ss)
where
  /-- The statements with the places that they store into. -/
  targets : List Stmt → List Stmt
    | [] => []
    | .assign p e :: ss => .assign (wrappedPlace k p) e :: targets ss
    | .ifElse c x y :: ss => .ifElse c (targets x) (targets y) :: targets ss
    | .whileLoop c x :: ss => .whileLoop c (targets x) :: targets ss
    | s :: ss => s :: targets ss

/-- The function `fd` with the dictionary `k` as its last parameter in the place of
`**k`. -/
def takingDictionary (fd : FunDecl) : FunDecl :=
  match keywordsParam? fd with
  | some p => { fd with params := fd.params.dropLast ++ [⟨.owned, bareName p.name, keywordsTy p.ty⟩]
                        body := wrappedUses (bareName p.name) fd.body }
  | none => fd

/-- The copy of `fd`, with the name `name`, for calls that give its parameter `**k`, `p`,
the arguments named `keys`. The dictionary dies before the parameters that stand before it, as
an unused parameter does. -/
def withKeys (fd : FunDecl) (p : Param) (name : Name) (keys : List Name) : FunDecl :=
  let k := bareName p.name
  let slot (x : Name) := keywordSlot k x
  let t := keywordsTy p.ty
  let store := keys.map fun x => Stmt.expr (.method (.var k) "__setitem__" [.str (x.replace "`" ""), .transfer (.var (slot x))])
  let dies := fun (q : Param) => q.conv == .owned && !(q.ty.isNum || q.ty == .bool) && !namedIn (bareName q.name) fd.body
  let unused := (fd.params.dropLast.filter dies).reverse.map fun q => Stmt.discard (.place (.var (bareName q.name)))
  { fd with name, params := fd.params.dropLast ++ keys.map fun x => ⟨.owned, slot x, p.ty⟩
            body := .decl k t (some (.call (typeName t) [])) :: store ++ unused ++ wrappedUses k fd.body }

/-- The key in `Program.markers` of the declaration `fd` of the struct `owner`, or of
none: the initializers of a struct are numbered there from 0, and the last has no
number of its own among the methods (`renameInits`). -/
def markersKey (prog : Program) (owner : Option Name) (fd : FunDecl) : Name :=
  match owner.bind (findStruct prog) with
  | some sd =>
    let number := if fd.name == "__init__" then sd.earlierInits.length else (overloadIndex fd.name).getD 0 - 1
    sd.name ++ "." ++ if initName fd.name then overloadName "__init__" number else fd.name
  | none => fd.name

/-- The lists of names that the calls `calls` may give the `**k` of `d`, but those that give it
a dictionary, `**e`. A method's receiver may be an argument or not. -/
def PackDecl.keyLists (prog : Program) (d : PackDecl) (calls : List CallShape) : List (List Name) :=
  let ps := formals ((prog.markers.lookup (markersKey prog d.owner d.fd)).getD {}) [] d.fd.params
  let ns (n : Nat) := if d.owner.isSome then [n, n + 1] else [n]
  ((calls.filter fun (f, _, keys) => f == d.called && !keys.contains keywordsMark).flatMap fun (_, n, keys) =>
    (ns n).map fun n => spareKeywords ps (List.replicate n none ++ keys.map some)).eraseDups

/-- The name of the copy of `d` for the arguments named `keys`. -/
def PackDecl.keyedName (prog : Program) (d : PackDecl) (keys : List Name) : Name :=
  match (d.owner.bind (findStruct prog)), initName d.fd.name with
  | some sd, true => initCopy sd "__init__" ((overloadIndex d.fd.name).getD 0) (keysNumber keys)
  | _, _ => keywordsCopy d.fd.name keys

/-- The declarations with a parameter `**k`. -/
def keywordDecls (prog : Program) : List PackDecl :=
  let decl (owner : Option Name) (fd : FunDecl) : Option PackDecl :=
    if (keywordsParam? fd).isNone then none else
      let d : PackDecl := { owner, fd }
      some { d with generics := (prog.generics.lookup d.key).getD [] }
  prog.funs.filterMap (decl none) ++ prog.structs.flatMap fun sd =>
    (sd.methods ++ sd.init.toList).filterMap (decl (some sd.name))

/-- The program `prog` with each function that has a parameter `**k` taking a dictionary, and with the
copies of it that the program's calls need (`withKeys`). -/
def withKeywords (prog : Program) : Program :=
  let ds := keywordDecls prog
  if ds.isEmpty then prog else
  let calls := programCalls prog
  let marked := ds.foldl (init := prog.markers) fun ms d =>
    let key := markersKey prog d.owner d.fd
    let m := { (ms.lookup key).getD {} with keywords := (keywordsParam? d.fd).map (·.ty) }
    ms.filter (·.1 != key) ++ [(key, m)]
  let base : Program := { prog with
    markers := marked
    funs := prog.funs.map takingDictionary
    structs := prog.structs.map fun (sd : StructDecl) => { sd with
      init := sd.init.map takingDictionary, methods := sd.methods.map takingDictionary
      replacedInits := sd.replacedInits.map takingDictionary } }
  ds.foldl (init := base) fun out d => (d.keyLists prog calls).foldl (init := out) fun out keys =>
    let name := d.keyedName prog keys
    let own := { d with fd := withoutArchetypes d.key d.generics d.fd }
    match keywordsParam? own.fd with
    | none => out
    | some p =>
    let fd := withKeys own.fd p name keys
    let out := match d.owner with
      | none => Program.adding out [] [fd]
      | some s =>
        let out := Program.adding out [(s, fd)] []
        { out with structs := out.structs.map fun (sd : StructDecl) => if sd.name != s then sd else
            { sd with statics := if sd.statics.contains d.fd.name then sd.statics ++ [name] else sd.statics
                      required := if sd.required.contains d.fd.name then sd.required ++ [name] else sd.required } }
    declareGeneric out (d.key name) d.generics

end MojoGrimoire.Parse
