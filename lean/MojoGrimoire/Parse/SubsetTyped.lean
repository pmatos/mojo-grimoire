import MojoGrimoire.Parse.Infer
import MojoGrimoire.Parse.Outside
import MojoGrimoire.Parse.BuiltinNames
import MojoGrimoire.Check.ArrayMembers

/-!
The constructs outside the subset that only the types of a program find,
by the human's rulings of 2026-12-10 and 2026-12-11:

- a public compile-time member of a value, until compile-time parameters
  are modelled (#977). Only the members of the inferred receiver type
  count (`compileTimeMember`).
- a use of a member of the standard library's `List` whose types the
  model does not have yet, called, read or assigned (#911), until each
  type's own issue models it: the methods that take or give an
  `Optional`, an iterator, a hasher, a writer, a pointer, an allocation or
  a closure, or that raise, `index` among them; `__init__` and
  `__deinit__` read without a call; and the private methods and fields that Mojo does not
  hide, such as `_len` and `_realloc` (`unmodelledListMembers`). A name
  that `List` lacks stays `unknownAttribute`, as the compiler reports it;
- a use of a member of an array whose types the model does not have yet
  (`MojoGrimoire.Check.arrayOutsideMembers`), by the same ruling, which
  the ruling on #912 extends to an array. A member of that name of a
  struct, or of a value whose type inference does not give, is checked as
  usual;
- a call of a function that declares `raises`, made in a function that
  does not (#938), until `raise` and `try` are modelled: the compiler
  reports it as "cannot call function that may raise in a context that
  cannot raise", whose class waits for them. The call may be one that an
  operator, a subscript, a test, a call of a value, a construction or
  `p += e` makes, as inference makes each of them a call of its method. No
  function of the standard library that the model runs raises: `index`,
  the one method of `List` that does, is outside the subset already;
- a slice that the model does not run (#1225): a slice of a list with no
  step, which gives a `Span`; one of any other value that may have it; and a
  `ref` bound to the list a slice gives (#124). A slice whose parts do not
  fit is left to the checker.

The walk follows the subset's (`MojoGrimoire.Parse.Stmt.blockOutside`),
statement by statement in the order of the file, each before the
statements it holds, and reports the line where the statement starts. It
infers each statement as inference does, from the types of the variables
declared before it (`MojoGrimoire.Parse.inferStmt`), and looks at what
inference makes of it: the type of a member's receiver, and the method
that an operator calls.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

/-- The members of the standard library's `List` that the pinned compiler
has and whose types the model does not have yet (#911). The others that
the model does not run, `__add__`, `__iadd__`, `__mul__`,
`__imul__`, `capacity` and `reserve`, take and give types it has, and
stay unknown attributes until their own issues (#908, #909). -/
def unmodelledListMembers : List Name :=
  ["index", "try_index", "__iter__", "__reversed__", "__hash__", "write_to", "write_repr_to",
   "unsafe_ptr", "unsafe_take_allocation", "deinit_with",
   "_len", "_storage", "_realloc", "_grow_amortized", "_unchecked_grow", "_storage_ptr",
   "_unsafe_next_uninit_ptr", "_unsafe_assume_destroyed_and_deallocate", "_dangling_storage",
   "_dealloc_storage", "_write_self_to", "_annotate_new", "_annotate_delete",
   "_annotate_increase", "_annotate_shrink", "_PointerType", "_InteriorOrigin"]

/-- The functions of the declarations `ds`, in the order of the file, that
declare `raises`: the struct of a method, `none` for a free function, and
the name that inference calls it by, which for the `k`-th declaration of
an overloaded name is `overloadName` of it and `k`, as
`MojoGrimoire.Parse.renameDecls` names it. -/
def raisingNames (ds : List Declared) : List (Option Name × Name) :=
  let step (acc : List (Option Name × Name) × List (Option Name × Name)) (d : Declared) :=
    let key := (d.owner, d.decl.name)
    let name := overloadName d.decl.name (acc.2.countP (· == key))
    (if d.raises then (d.owner, name) :: acc.1 else acc.1, key :: acc.2)
  (ds.foldl step ([], [])).1

/-- What the typed walk of one body needs: the program as inference reads
it, the functions that declare `raises`, whether the body's own function
does, and the type it expects of a returned value and its `out` result
(`FunDecl.inferStart`). -/
structure TypedScope where
  prog : Program
  raising : List (Option Name × Name)
  raises : Bool
  result : Ty
  out : Option Name
  bound : List Name

/-- The call of the method `m` of the struct `s`, or of the function `m`
when `s` is `none`, if it declares `raises` and the body does not. An
overloaded name is called by the internal name of the declaration that
inference picked, and only that declaration counts. The methods have
their final names after comparison defaults are supplied (#194). -/
def TypedScope.raisingOf (sc : TypedScope) (s : Option Name) (m : Name) : Option String :=
  if sc.raises then none else
  let method := declaredMethod sc.prog (s.map Ty.struct) m
  if method.elim (sc.raising.contains (s, m)) (·.2.raises) then
    some (outsideRaisingCall (s.elim (baseName m) (s!"{·}.{baseName m}")))
  else none

/-- The raising call that a call of the callee `f` is, where the names of
`env` are in scope: a method that the callee names, the initializer of a
struct, which wins over a function of its name, or a function that no
variable hides. -/
def TypedScope.raisingCall (sc : TypedScope) (env : TyEnv) (f : Name) : Option String :=
  match calleeMethod f with
  | some (s, m, _) => sc.raisingOf (some s) m
  | none =>
    if (env.lookup f).isSome then none
    else if (MojoGrimoire.Check.findStruct sc.prog f).isSome then sc.raisingOf (some f) "__init__"
    else sc.raisingOf none f

/-- The public compile-time members of a value of type `t` (#977).
A list and an array name their element and iterator types. An ordinary
struct has the move and destruction flags, but the copy flag requires
copying. An explicit field or method of the struct keeps its meaning. -/
def compileTimeMember (prog : Program) (t : Ty) (m : Name) : Bool :=
  let copy := m == "__unsafe_is_trivially_copyable"
  let flag := copy || m == "__unsafe_is_trivially_movable" || m == "__unsafe_is_trivially_deinitable"
  let scalar := flag || ["MIN", "MAX", "ConversionToPythonErrorType"].contains m
  match t with
  | .list _ | .array .. =>
    flag || ["T", "IteratorType", "IteratorOwnedType"].contains m
  | .bool => scalar
  | .int => scalar || ["MIN_FINITE", "MAX_FINITE", "dtype", "DTYPE", "length",
    "device_type", "ParamListType", "static_value", "is_static_value", "is_tuple", "is_value"].contains m
  | .struct s =>
    flag && (MojoGrimoire.Check.findStruct prog s).any fun sd =>
      (!copy || sd.copying != .none) && (MojoGrimoire.Check.fieldTy sd m).isNone &&
        (MojoGrimoire.Check.findMethod sd m).isNone
  | _ => false

/-- A member of a place, called or not, is outside the subset if it is
a compile-time member, a member of a list or an array whose types the
model lacks, or a call of a method that may raise where raising is
not allowed. -/
def TypedScope.memberOutside (sc : TypedScope) (env : TyEnv) (p : Place) (m : Name) (call : Bool) :
    Option String := do
  let t ← env.placeTy sc.prog p
  if compileTimeMember sc.prog t m then return s!"the compile-time member `{m}`"
  match t with
  | .list _ =>
    -- A supported call already has its sized name (#1218).
    if unmodelledListMembers.contains m || m == "byte_length" ||
        (!call && (m == "__init__" || m == "__deinit__")) then some (outsideListMember m) else none
  | .array .. =>
    if MojoGrimoire.Check.arrayOutsideMembers.contains m then some (outsideArrayMember m) else none
  | .struct s => if call then sc.raisingOf (some s) m else none
  | _ => none

/-- Whether the signature `sig` of a callee that takes `n` arguments returns
a value. With another number of arguments, the checker reports the call. -/
def returnsValue (n : Nat) (sig : MojoGrimoire.Check.Signature) : Bool :=
  sig.origin.isNone && sig.params.length == n

/-- The construct outside the subset that a field, element or method of the
call `e` is, when `e` gives a value (#206), as `len` does. A call that does
not resolve is left for the checker. -/
def TypedScope.boundValue (sc : TypedScope) (env : TyEnv) (e : Expr) : Option String :=
  let value := "a field, element or method of a call that returns a value"
  let method (p : Place) (m : Name) (n : Nat) : Option String :=
    if ((env.placeTy sc.prog p).bind fun t =>
        (MojoGrimoire.Check.methodSig sc.prog t m n).toOption).any (returnsValue n) then
      some value else none
  match e with
  | .call f args => match MojoGrimoire.Check.callSig sc.prog f with
    | .ok sig => if returnsValue args.length sig then some value else none
    | .error _ => if f == "len" && (env.lookup f).isNone then some value else none
  | .method p m args => method p m args.length
  | .copy p => method p "copy" 0
  | _ => none

/-- Whether a part of a slice of type `t` fits one, or has no type. -/
def sliceBoundFits : Option Ty → Bool
  | none | some .int | some .noneType | some .unknown => true
  | _ => false

/-- The construct outside the subset that the slice `m` of the place `p`
with the parts `args` is (#1225). A contiguous slice of a list whose parts
fit gives a `Span`, which the model lacks; one whose parts do not fit is
the checker's error. The slices of an array and of other values, but for
those that the compiler rejects for their type, are not modelled either. -/
def TypedScope.sliceOutside (sc : TypedScope) (env : TyEnv) (p : Place) (m : Name)
    (args : List Expr) : Option String :=
  (sliced m).bind fun s =>
    let other := some "a slice of a value that is not a `List`"
    match env.placeTy sc.prog p with
    | some (.list _) =>
      if (sliceOf m).isSome && !s.strided &&
          args.all fun a => !(a matches .list ..) &&
            sliceBoundFits (inferExpr sc.prog env .unknown a).2 then
        some "a contiguous slice, which gives a `Span`" else none
    | some (.array ..) => if s.strided then none else other
    | some (.struct n) => if MojoGrimoire.Check.hasMethod sc.prog (.struct n) "__getitem__" then other else none
    | some .bool => none
    | none => if (env.lookup (MojoGrimoire.Check.splitPlace p).1).isSome then other else none
    | some _ => other

/-- The construct outside the subset that a `ref` bound to `e` is when `e`
is a strided slice: it binds the list that the slice gives, a temporary,
which the model does not bind a `ref` to yet (#124). -/
def refSliceOutside : Expr → Option String
  | .method _ m _ =>
    if (sliceOf m).any (·.strided) then some "a `ref` bound to the list a slice gives" else none
  | _ => none

/-- A call of `range` outside `List[T](...)`, which is in the subset as the
argument of `__init__` on a list too: that of the call of the method `m` on
the place `p` with the arguments `args`, when it is `__init__` on something
else. -/
def TypedScope.rangeOutside (sc : TypedScope) (env : TyEnv) (p : Place) (m : Name) :
    List Expr → Option String
  | [.call "range" _] =>
    if m == "__init__" && !(env.placeTy sc.prog p matches some (.list _)) &&
        MojoGrimoire.Check.builtinRange sc.prog "range" && (env.lookup "range").isNone then some outsideRange
    else none
  | _ => none

mutual
/-- The first construct outside the subset in the inferred place `p`,
where the names of `env` are in scope. It may be a member of a value
(`TypedScope.memberOutside`) or a subscript of a struct whose getter raises. -/
def Place.typedOutside (sc : TypedScope) (env : TyEnv) : Place → Option String
  | .var _ => none
  | .field p f => Place.typedOutside sc env p <|> sc.memberOutside env p f false
  | .index p i =>
    Place.typedOutside sc env p <|> Expr.typedOutside sc env i <|>
      match env.placeTy sc.prog p with
      | some (.struct s) => sc.raisingOf (some s) "__getitem__"
      | _ => none
  | .transferred p => Place.typedOutside sc env p

/-- The first construct outside the subset in the inferred expression `e`,
in the order of its text. -/
def Expr.typedOutside (sc : TypedScope) (env : TyEnv) : Expr → Option String
  | .int _ | .bool _ | .str _ => none
  | .place p | .transfer p | .copy p => Place.typedOutside sc env p
  | .funRef _ => none
  | .callValue t c args =>
    Expr.typedOutside sc env c <|>
      (if !sc.raises && t matches .fn _ _ true then some (outsideRaisingCall "function value")
       else none) <|> Expr.listTypedOutside sc env args
  | .call f args => sc.raisingCall env f <|> Expr.listTypedOutside sc env args
  | .method p m args =>
    Place.typedOutside sc env p <|> sc.memberOutside env p m true <|>
      sc.rangeOutside env p m args <|> sc.sliceOutside env p m args <|> Expr.listTypedOutside sc env args
  | .unary _ a => Expr.typedOutside sc env a
  | .binary _ a b => Expr.typedOutside sc env a <|> Expr.typedOutside sc env b
  | .list _ es | .listInit _ es => Expr.listTypedOutside sc env es
  | .withDrops e _ _ _ | .temp _ e => Expr.typedOutside sc env e

/-- The first construct outside the subset in the expressions `es`. -/
def Expr.listTypedOutside (sc : TypedScope) (env : TyEnv) : List Expr → Option String
  | [] => none
  | e :: es => Expr.typedOutside sc env e <|> Expr.listTypedOutside sc env es
end

/-- What the walk looks at in the target `p` of an assignment: `q` alone
for `q.__init__` and `q.__deinit__` of a list `q`, which the checker rejects
(`MojoGrimoire.Check.memberTy`). -/
def TypedScope.assigned (sc : TypedScope) (env : TyEnv) : Place → Place
  | p@(.field q m) =>
    if (m == "__init__" || m == "__deinit__") && env.placeTy sc.prog q matches some (.list _) then q else p
  | p => p

/-- The first construct outside the subset in the inferred statement `st`,
but in the blocks it holds. -/
def Stmt.ownTypedOutside (sc : TypedScope) (env : TyEnv) : Stmt → Option String
  | .decl _ _ init | .ret init => init.bind (Expr.typedOutside sc env)
  | .refDecl x e => refSliceOutside e <|> Expr.typedOutside sc env e <|>
      if isRefCallName sc.bound x then sc.boundValue env e else none
  | .expr e | .discard e => Expr.typedOutside sc env e
  | .assign p e => Place.typedOutside sc env (sc.assigned env p) <|> Expr.typedOutside sc env e
  | .print args => Expr.listTypedOutside sc env args
  | .ifElse c _ _ | .whileLoop c _ => Expr.typedOutside sc env c
  | .pass | .loopExit _ | .drop _ | .dropIfPresent _ => none

/-- Fails with the construct `found`, if any, of the statement whose index
is `k`. -/
def foundTyped (k : Nat) : Option String → Except (Nat × String) Unit
  | some m => throw (k, m)
  | none => pure ()

mutual
/-- Walks the statement `st`, whose index is `k`, where the names of `env`
are in scope, as `Stmt.outside` does: fails with the index of the
statement that holds the first construct outside the subset that the
types find, and the construct, or gives the index after `st` and those it
holds, and the types in scope after it. The condition of an `if` or a
loop is inferred as a condition (`inferCond`), and its blocks statement
by statement. -/
def Stmt.typedOutside (sc : TypedScope) (env : TyEnv) (k : Nat) :
    Stmt → Except (Nat × String) (Nat × TyEnv)
  | .ifElse c a b => do
    foundTyped k (Expr.typedOutside sc env (inferCond sc.prog env c))
    let k' ← Stmt.blockTypedOutside sc env (k + 1) a
    pure (← Stmt.blockTypedOutside sc env k' b, env)
  | .whileLoop (.call forHeader [source]) (.decl x _ none :: body) => do
    let (source, _) := inferExpr sc.prog env .unknown source
    foundTyped k (Expr.typedOutside sc env source)
    let element := match source with
      | .call "range" args => rangeElement sc.prog env args
      | _ => Ty.unknown
    pure (← Stmt.blockTypedOutside sc (env.counter x element) (k + 2) body, env)
  | .whileLoop c body => do
    foundTyped k (Expr.typedOutside sc env (inferCond sc.prog env c))
    pure (← Stmt.blockTypedOutside sc env (k + 1) body, env)
  | st => do
    let (st', env') := inferStmt sc.prog sc.result sc.out env st
    foundTyped k (Stmt.ownTypedOutside sc env st')
    pure (k + 1, env')

/-- Walks the statements `b` of a block, from the index `k`, as
`Stmt.typedOutside` does, and gives the index after them. -/
def Stmt.blockTypedOutside (sc : TypedScope) (env : TyEnv) (k : Nat) :
    List Stmt → Except (Nat × String) Nat
  | [] => pure k
  | st :: rest => do
    let (k', env') ← Stmt.typedOutside sc env k st
    Stmt.blockTypedOutside sc env' k' rest
end

/-- The first construct outside the subset that the types find in the body
of the function `d`, as declared in the program `raw`, which inference
reads as `prog`, at the line where its statement starts: `lines` gives
the line of each statement of the body, in the order of the walk. The
body is read as inference reads it, with its builtin type names bound,
the types that a variable hides marked, `Self` resolved, and shadowing
variables renamed, and with the structs that the declarations resolve in their order, `resolved`. -/
def Declared.typedOutside (raw prog : Program) (resolved : List Name)
    (raising : List (Option Name × Name)) (d : Declared) (lines : List Nat)
    (bound : List Name) : Option Outside :=
  let fd := FunDecl.markHidden (FunDecl.bindBuiltin raw d.decl)
  let fd := FunDecl.unshadow (d.owner.elim fd (FunDecl.withSelf · fd))
  let (result, out, env) := FunDecl.inferStart resolved fd
  match Stmt.blockTypedOutside ⟨prog, raising, d.raises, result, out, bound⟩ env 0 fd.body with
  | .error (k, m) => some ⟨lines.getD k 0, m⟩
  | .ok _ => none

/-- The first construct outside the subset that the types find in the
program `raw`, as parsed, whose declarations are `declared`, in the order
of its file: `bodies` gives each function, method, initializer and
destructor in that order, as declared, with the lines of its
statements. -/
def typedOutsideSubset (raw : Program) (declared : List Declared)
    (bodies : List (Declared × List Nat)) (bound : List Name) : Option Outside :=
  let prog := supplyComparisons (renameOverloads (unshadow (resolveSelf (markHidden raw))))
  let resolved := MojoGrimoire.Check.resolvedInOrder prog
  let raising := raisingNames declared
  bodies.findSome? fun (d, lines) => d.typedOutside raw prog resolved raising lines bound

end MojoGrimoire.Parse
