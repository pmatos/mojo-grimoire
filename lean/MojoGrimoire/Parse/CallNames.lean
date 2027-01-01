import MojoGrimoire.Core.Optional
import MojoGrimoire.Core.Program

/-!
The names that a body mentions: the functions that it calls, the structs in the
types written there, and what it names without a call (`namedValue`). They say
which instances of generic functions a program has.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core

mutual
/-- The names of the structs in the type `t`. -/
def Ty.structNames : Ty → List Name
  | .struct s => [s]
  | .list t | .listIter t _ | .array t _ => Ty.structNames t
  | .fn ps r _ => FnParams.structNames ps ++ Ty.structNames r
  | _ => []

/-- The names of the structs in the types of the parameters `ps`. -/
def FnParams.structNames : FnParams → List Name
  | .nil => []
  | .cons _ _ t ps => Ty.structNames t ++ FnParams.structNames ps
end

/-- What `Expr.callNames` gives for a use of the name `x` that is no call. If
`x` is a function, its value may be called elsewhere. -/
def namedValue (x : Name) : Name := "$value of " ++ x

/-- What the names of the functions that stand for methods start with, which
no program can write. -/
def methodValueMark : Name := "$method"

/-- The name of a struct's destructor. -/
def destructorName : Name := "__deinit__"

mutual
/-- The names of the functions that the place `p` calls, and of the structs
in the types written there, what it names (`namedValue`), and the name of a destructor. -/
def Place.callNames : Place → List Name
  | .var x => namedValue x :: if isLibraryName x then [x] else []
  | .field p f => (if f == destructorName then [f] else []) ++ Place.callNames p
  | .transferred p => Place.callNames p
  | .index p i => Place.callNames p ++ Expr.callNames i
  | .deref _ e => Expr.callNames e

/-- The names of the functions that the expression `e` calls, or names
(`namedValue`), and of those that stand for methods. -/
def Expr.callNames : Expr → List Name
  | .place p | .transfer p | .copy p => Place.callNames p
  | .call f args => f :: Expr.listCallNames args
  | .method p m args =>
    -- The name of a type before a method, as in `Atomic[Int].load(p)`.
    let owner := match p with
      | .var s => if isAppliedName s then [s] else []
      | _ => Place.callNames p
    (viaParts m).2 :: owner ++ Expr.listCallNames args
  | .unary _ x | .temp _ x => Expr.callNames x
  | .binary _ x y => Expr.callNames x ++ Expr.callNames y
  | .list t es | .listInit t es => Ty.structNames t ++ Expr.listCallNames es
  | .callValue t c args => Ty.structNames t ++ Expr.callNames c ++ Expr.listCallNames args
  | .withDrops x .. => Expr.callNames x
  | .funRef f => if f.startsWith methodValueMark then [f] else
      -- The instance of a generic function is declared for its value too.
      (if f.endsWith "]" then [f] else []) ++ [namedValue f]
  | _ => []

/-- The names of the functions that the expressions `es` call. -/
def Expr.listCallNames : List Expr → List Name
  | [] => []
  | e :: es => Expr.callNames e ++ Expr.listCallNames es
end

mutual
/-- The names of the functions that the statement `st` calls. -/
def Stmt.callNames : Stmt → List Name
  | .decl _ t init => Ty.structNames t ++ (init.map Expr.callNames).getD []
  | .refDecl _ e | .expr e | .discard e => Expr.callNames e
  | .assign p e => Place.callNames p ++ Expr.callNames e
  | .print args => "print" :: Expr.listCallNames args
  | .ifElse c x y => Expr.callNames c ++ Stmt.blockCallNames x ++ Stmt.blockCallNames y
  | .whileLoop c body => Expr.callNames c ++ Stmt.blockCallNames body
  | .ret value => (value.map Expr.callNames).getD []
  | _ => []

/-- The names of the functions that the statements `body` call. -/
def Stmt.blockCallNames : List Stmt → List Name
  | [] => []
  | st :: rest => Stmt.callNames st ++ Stmt.blockCallNames rest
end

/-- Whether the function `fd` calls something with empty brackets, `f[](x)`. -/
def FunDecl.emptyBrackets (fd : FunDecl) : Bool := (Stmt.blockCallNames fd.body).any (·.endsWith "[]")

/-- Whether a function or a method of the program `prog` does (`FunDecl.emptyBrackets`). -/
def callsEmptyBrackets (prog : Program) : Bool :=
  prog.funs.any FunDecl.emptyBrackets || prog.structs.any fun sd =>
    (sd.init.toList ++ sd.replacedInits ++ sd.methods).any FunDecl.emptyBrackets

end MojoGrimoire.Parse
