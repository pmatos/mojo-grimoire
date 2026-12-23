import MojoGrimoireGen.Checksum
import MojoGrimoireGen.Full.Tuples

/-!
The parts that the rejected programs are made of (`MojoGrimoireGen.Reject`):
values of a type, and changes that add a function, a struct or statements to a
program. The names they add start with `m`, which no generated name does.
-/

namespace MojoGrimoireGen.Reject

open MojoGrimoire.Core

/-- A value of the type `t`: a literal, an empty list or `Optional`, or a
construction or a tuple of such values, `fuel` types deep. -/
def valueOf (prog : Program) (t : Ty) : Nat → Expr
  | 0 => .int 0
  | fuel + 1 => match t with
    | .int => .int 0
    | .num n => .call n.name [.int 0]
    | .bool => .bool false
    | .string => .call "String" [.str ""]
    | .list u => .list (.list u) []
    | .struct s => match prog.structs.find? (·.name == s) with
      | some sd => .call s (sd.fields.map fun (_, ft) => valueOf prog ft fuel)
      | none => .int 0
    | t => match Full.elemTys? t with
      | some ts => Full.tupleLit (ts.map fun et => valueOf prog et fuel)
      | none => if (Full.heldTy? t).isSome then .list t [] else .int 0

/-- A value of the type `t`. -/
def value (prog : Program) (t : Ty) : Expr := valueOf prog t (2 * prog.structs.length + 3)

/-- `prog` with its declarations in the default order, after one was added
or changed. -/
def reorder (prog : Program) : Program := { prog with order := { prog with order := [] }.declOrder }

/-- `prog` with the statements `ss` at the end of `main`. -/
def atEnd (prog : Program) (ss : List Stmt) : Program :=
  { prog with funs := prog.funs.map fun fd =>
      if fd.name == "main" then { fd with body := fd.body ++ ss } else fd }

/-- `prog` with the function `fd` added before `main`. -/
def addFun (prog : Program) (fd : FunDecl) : Program :=
  let (mains, others) := prog.funs.partition (·.name == "main")
  reorder { prog with funs := others ++ [fd] ++ mains }

/-- `prog` with the struct `sd` added after its own. -/
def addStruct (prog : Program) (sd : StructDecl) : Program :=
  reorder { prog with structs := prog.structs ++ [sd] }

/-- A `@fieldwise_init` struct of the fields `fields`, copied as `c`. -/
def plainStruct (name : Name) (fields : List (Name × Ty)) (c : Copying := .none) : StructDecl :=
  { name, fields, copying := c, fieldwiseInit := true, init := none, deinit := none, methods := [],
    conformances := copyingTraits c }

/-- `prog` with the function `f` changed by `g`. -/
def changeFun (prog : Program) (f : Name) (g : FunDecl → FunDecl) : Program :=
  { prog with funs := prog.funs.map fun fd => if fd.name == f then g fd else fd }

/-- The structs of the program, without its traits. -/
def structsOf (prog : Program) : List StructDecl := prog.structs.filter (!·.trait)

/-- A struct of the program that `p` holds for, or else the struct `M0`
of one `Int` field, added to it: the struct's name, and the program. -/
def structWhere (prog : Program) (p : StructDecl → Bool) : Name × Program :=
  match (structsOf prog).find? p with
  | some sd => (sd.name, prog)
  | none => ("M0", addStruct prog (plainStruct "M0" [("a", .int)]))

/-- A call of `fd` from the end of `main`, as a statement: the locals that
its `mut` and `ref` arguments need, and the call with the arguments
changed by `change`. -/
def callOf (prog : Program) (fd : FunDecl) (change : List Expr → List Expr) : List Stmt :=
  let parts := (fd.params.zip (List.range fd.params.length)).map fun (p, j) =>
    if p.name == accName then ([], Expr.place acc)
    else match p.conv with
      | .mutable | .ref =>
        let x := s!"ma{j}"
        ([Stmt.decl x p.ty (some (value prog p.ty))], Expr.place (.var x))
      | _ => ([], value prog p.ty)
  let call := Expr.call fd.name (change (parts.map (·.2)))
  parts.flatMap (·.1) ++ [if fd.result == .noneType then .expr call else .discard call]

/-- The functions of the program but `main` and the generic ones, whose
parameters may be of no type that has a value. -/
def funsOf (prog : Program) : List FunDecl :=
  prog.funs.filter fun fd => fd.name != "main" && (prog.generics.lookup fd.name).isNone

/-- `var x: List[Int] = [1]`. -/
def oneList (x : Name) : Stmt := .decl x (.list .int) (some (.list .unknown [.int 1]))

/-- `x[k]`. -/
def elemOf (x : Name) (k : Expr) : Expr := .place (.index (.var x) k)

/-- `var m0 = [List[Int]()]`, an array of lists. -/
def arrayOfLists : Stmt := .decl "m0" .unknown (some (.list .unknown [.list (.list .int) []]))

end MojoGrimoireGen.Reject
