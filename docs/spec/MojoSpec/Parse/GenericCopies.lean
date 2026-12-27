import VersoManual
import MojoGrimoire.Parse.GenericCopies
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "What an instance copies: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.Stmt.declared MojoGrimoire.Parse.Stmt.blockDeclared MojoGrimoire.Parse.boundedPlaces MojoGrimoire.Parse.withGenericCopies
*Rule: which variables an instance copies.* A parameter, a variable or the result
of a generic function is copied at its last use, never moved, when the function
declares it with a type parameter as its type. In

```
def both[T: ImplicitlyCopyable & Deinitable](value: T, plain: W):
    var a = value
    var b = a
    var c = plain
    var d = c
```

`b` is a copy of `a` in every instance, `both[W]` too, and `d` takes the value of
`c`. A variable of an inner block counts in the same way.
:::

:::readable MojoGrimoire.Parse.Stmt.keepingCopies MojoGrimoire.Parse.Stmt.blockKeepingCopies
*Rule: a copy that stands alone.* The statement `T(copy=value)` of a generic function
makes a copy in every instance, and the copy dies at once.
:::

:::readable MojoGrimoire.Parse.Stmt.refNames MojoGrimoire.Parse.Stmt.blockRefNames MojoGrimoire.Parse.FunDecl.refNames MojoGrimoire.Parse.withHeldCopies
*Rule: a `ref` gives nothing away.* After `ref r = make()` the name `r` refers to a value
that nothing else holds, and that lives until the last use of `r`. An owning destination
that is given `r`, or a part of it, gets a copy even at that last use, and then the
value dies. So `take(r)` needs a type that is implicitly copyable. In

```
var a = make()
take(a)
ref r = make()
take(r)
```

the first call moves its value and the second one copies it. Functions of one name are told apart, so a `ref r` in one says nothing of a variable `r`
in another.
:::

```pins

MojoGrimoire.Parse.Stmt.declared 194212250068741888

MojoGrimoire.Parse.Stmt.blockDeclared 3170586186819643037

MojoGrimoire.Parse.boundedPlaces 15744138899561314200

MojoGrimoire.Parse.withGenericCopies 18242264600327443616

MojoGrimoire.Parse.Stmt.keepingCopies 3789057824453067300

MojoGrimoire.Parse.Stmt.blockKeepingCopies 14551142685465505350

MojoGrimoire.Parse.Stmt.refNames 7211037574033948799

MojoGrimoire.Parse.Stmt.blockRefNames 3259763903068495790

MojoGrimoire.Parse.FunDecl.refNames 16049493076293066513

MojoGrimoire.Parse.withHeldCopies 12491369959063329688
```
