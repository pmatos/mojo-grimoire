import MojoGrimoire.Parse.Callees

/-!
The calls of a program, each with how many arguments it gives by position and
which by name (#1917). They tell which copies of a function that takes any number of
arguments the program needs (`MojoGrimoire.Parse.withPacks`,
`MojoGrimoire.Parse.withKeywords`).
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The name of the function that the callee `f` names, without type arguments. -/
def calledName (f : Name) : Name := (decodeInstance f).elim f (·.1)

/-- A call: the name it is written with, or that it is bound to, the number of its
arguments given by position, and the names of the others. -/
abbrev CallShape := Name × Nat × List Name

/-- The call of `f` with the arguments `args`. -/
def shapeOf (f : Name) (args : List Expr) : CallShape :=
  let names := args.map (splitKeyword · |>.1)
  (f, names.countP (·.isNone), names.filterMap id)

/-- The name in `Expr.callShapes` of a call of the value of the variable `f`. -/
def valueName (f : Name) : Name := "$value " ++ f

mutual
/-- The calls in the place `p`. -/
def Place.callShapes : Place → List CallShape
  | .var _ => []
  | .field p _ | .transferred p => Place.callShapes p
  | .index p i =>
    let args := (indices? i).getD [i]
    shapeOf "__getitem__" args :: shapeOf "__setitem__" args :: Place.callShapes p ++ Expr.callShapes i
  | .deref _ e => Expr.callShapes e

/-- The calls in the expression `e` (`Place.callShapes`). A call of a name may be
one of the value of a variable. -/
def Expr.callShapes : Expr → List CallShape
  | .place p | .transfer p | .copy p => Place.callShapes p
  | .call f args =>
    (match boundName? f with
      | some g => [(boundCallee (calleeTurns g).2, 0, [])]
      | none => [shapeOf (calledName f) args, shapeOf (valueName f) args]) ++ Expr.listCallShapes args
  | .method p m args =>
    shapeOf (calledName (viaParts m).2) args ::
      Place.callShapes p ++ Expr.listCallShapes args
  | .unary _ x | .temp _ x => Expr.callShapes x
  | .binary _ x y => Expr.callShapes x ++ Expr.callShapes y
  | .list _ es | .listInit _ es => Expr.listCallShapes es
  | .callValue _ c args => shapeOf "__call__" args :: Expr.callShapes c ++ Expr.listCallShapes args
  | .withDrops x .. => Expr.callShapes x
  | _ => []

/-- The calls in the expressions `es` (`Place.callShapes`). -/
def Expr.listCallShapes : List Expr → List CallShape
  | [] => []
  | e :: es => Expr.callShapes e ++ Expr.listCallShapes es
end

mutual
/-- The calls in the statement `s` (`Place.callShapes`). -/
def Stmt.callShapes : Stmt → List CallShape
  | .decl _ _ init => (init.map Expr.callShapes).getD []
  | .refDecl _ e | .expr e | .discard e => Expr.callShapes e
  | .assign p e => Place.callShapes p ++ Expr.callShapes e
  | .print args => Expr.listCallShapes args
  | .ifElse c x y => Expr.callShapes c ++ Stmt.blockCallShapes x ++ Stmt.blockCallShapes y
  | .whileLoop c body => Expr.callShapes c ++ Stmt.blockCallShapes body
  | .ret value => (value.map Expr.callShapes).getD []
  | _ => []

/-- The calls in the statements `body` (`Place.callShapes`). -/
def Stmt.blockCallShapes : List Stmt → List CallShape
  | [] => []
  | s :: rest => Stmt.callShapes s ++ Stmt.blockCallShapes rest
end

/-- The calls in the program (`Place.callShapes`). A call of a name that is a
declaration's or `String`'s calls the value of no variable, and one of the name of a field may
call its value. An initializer declared `@implicit` is called with one argument wherever its
struct is expected. -/
def programCalls (prog : Program) : List CallShape :=
  let bodies := prog.funs.map (·.body) ++ prog.structs.flatMap fun sd =>
    (sd.init.map (·.body)).toList ++ sd.deinit.toList ++ sd.methods.map (·.body)
  -- A variable may have the name of a function that is used as a value too.
  let made := prog.funs.map (·.name)
  let declared := "String" :: (made.filter (fun f => !made.contains (valueMaker f)) ++ prog.structs.map (·.name))
  let values := declared.map valueName
  let fields := prog.structs.flatMap fun sd => sd.fields.map (·.1)
  let converting : List CallShape := (prog.structs.filter fun (sd : StructDecl) => !sd.implicitInits.isEmpty).map fun sd => (sd.name, 1, [])
  (converting ++ bodies.flatMap Stmt.blockCallShapes).eraseDups.flatMap fun (f, call) =>
    if f.startsWith (valueName "") then if values.contains f then [] else [("__call__", call)]
    else (f, call) :: if fields.contains f then [("__call__", call)] else []

/-- The calls in the program, each with the number of its arguments given by position. -/
def programCallSizes (prog : Program) : List (Name × Nat) :=
  ((programCalls prog).map fun (f, n, _) => (f, n)).eraseDups

end MojoGrimoire.Parse
