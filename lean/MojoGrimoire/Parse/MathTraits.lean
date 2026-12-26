import MojoGrimoire.Parse.InputSource
import MojoGrimoire.Parse.Subscripts

/-!
The traits that the functions of rounding and of division ask for (#2047), as
declarations in the language itself. `ceil(a)` of a value of a program's own type is
`a.__ceil__()` if the type conforms to `Ceilable`, and so on for the others
(`askedMath?`); without the trait the call does not fit, though the method is there.
-/

namespace MojoGrimoire.Parse

open MojoGrimoire.Core MojoGrimoire.Check

/-- The traits, each with its declaration. -/
def mathTraits : List (Name × String) :=
  [("Ceilable", "
trait Ceilable:
    def __ceil__(self) -> Self: ...
"),
   ("Floorable", "
trait Floorable:
    def __floor__(self) -> Self: ...
"),
   ("Truncable", "
trait Truncable:
    def __trunc__(self) -> Self: ...
"),
   ("CeilDivable", "
trait CeilDivable:
    def __ceildiv__(self, denominator: Self) -> Self: ...
"),
   ("DivModable", "
trait DivModable(ImplicitlyCopyable, Movable):
    def __divmod__(self, denominator: Self) -> Tuple[Self, Self]: ...
"),
   ("Roundable", "
trait Roundable:
    def __round__(self) -> Self: ...

    def __round__(self, ndigits: Int) -> Self: ...
")]

/-- The functions, each with the trait that it asks for and the method that it calls. -/
def mathMethods : List (Name × Name × Name) :=
  [("ceil", "Ceilable", "__ceil__"), ("floor", "Floorable", "__floor__"), ("trunc", "Truncable", "__trunc__"),
   ("ceildiv", "CeilDivable", "__ceildiv__"), ("divmod", "DivModable", "__divmod__"),
   ("round", "Roundable", "__round__")]

/-- The program `prog`, parsed from the tokens `toks`, with the declarations of the traits
that it names after its own. Every file has `Roundable`, and imports the others. -/
def withMathTraits (toks : List Token) (prog : Program) : Program :=
  let own := prog.structs.map (·.name) ++ prog.funs.map (·.name) ++ prog.constants.map (·.name)
  let imported := importsOf toks
  mathTraits.foldl (init := prog) fun prog (k, source) =>
    if own.contains k || !toks.any (·.tok == .ident k) || (k != "Roundable" && !imported.contains k) then prog else
    match parseRaw source with
    | .error _ => prog
    | .ok lib => withDeclarations prog lib

/-- The method call that the call of `f` with the operands `args` is, when `f` is one of
`mathMethods` and the first operand is a struct that conforms to its trait. The receiver
is the value of the operand (`receiver`). -/
def askedMath? (prog : Program) (env : TyEnv) (receiver : Name → Expr → Place) (f : Name) (args : List Expr) :
    Option Expr := do
  let (k, m) ← mathMethods.lookup f
  guard ((builtinName prog f || prog.imported.contains f) && (findFun prog f).isNone && (env.lookup f).isNone)
  let a :: rest := args | none
  guard (args.all fun a => (splitKeyword a).1.isNone)
  let some t@(.struct s) := (inferExpr prog env .unknown a).2 | none
  guard (conformsTo prog t k && !(methodCallees prog s m).isEmpty)
  return bindMethod prog env (receiver ("$ref$" ++ f) a) m rest

end MojoGrimoire.Parse
