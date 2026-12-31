import VersoManual
import MojoGrimoire.Parse.Lowering
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Statements before a statement" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Parse.Lowering MojoGrimoire.Parse.LowerM MojoGrimoire.Parse.BodyScope.emitBefore MojoGrimoire.Parse.BodyScope.emit MojoGrimoire.Parse.asBlock MojoGrimoire.Parse.hiddenName MojoGrimoire.Parse.turnName MojoGrimoire.Parse.elementName MojoGrimoire.Parse.BodyScope.heldValue MojoGrimoire.Parse.BodyScope.typeOf
*Definition: statements before a statement.* A statement may stand for some
statements that run before it, with hidden variables that hold their values,
and then for itself, with a hidden variable moved in place of an expression.
:::

:::readable MojoGrimoire.Parse.BodyScope.assignTo
*Rule: an assignment inside an expression.* `x := e` does what the statement
`x = e` does, and its value is then $`x`. So a type kept in memory is not
copied, and a later operand that changes $`x` changes the value too. For a type
passed by value, such as `Int`, the value is the one that was assigned. $`x`
must exist, for `:=` declares nothing, and it may be uninitialized before.
:::

:::readable MojoGrimoire.Parse.BodyScope.chooseView MojoGrimoire.Parse.ChosenArm MojoGrimoire.Parse.BodyScope.chosen MojoGrimoire.Parse.BodyScope.giveBounds MojoGrimoire.Parse.BodyScope.shownPlace
*Rule: evaluating a conditional of views.* In `xs[a:b] if c else ys[d:e]` the
condition runs first, and then the bounds of the arm that it chooses. The
result is the slice with those bounds of the list that it chooses. A bound that
is not written is the start or the end of that list. When the arms slice places
of two types, such as a list and a view, each place first becomes a view of
all its elements, which only reads when one of the places holds a view that does. An arm that is a conditional itself runs its condition where its
bounds would run, so of `xs[a:] if c else (ys[b:] if d else zs[e:])` only the parts on the way to the
chosen slice run.
:::

:::readable MojoGrimoire.Parse.valueConditional? MojoGrimoire.Parse.BodyScope.typeInPlace? MojoGrimoire.Parse.storesDirectly
*Definition: storage for a conditional.* The value of a conditional that
is no reference to a place and no view can be made where the statement puts it when it has a type other than `None`, which
is the one expected if there is one, and when an assignment stores into the
place directly: a variable, what a returned reference points to, or a field or
an element of one that no setter writes. An index that runs a call runs first, once, and the element that it
finds is then such a place, as in `l[f()] = a if c else b`.
:::

:::readable MojoGrimoire.Parse.BodyScope.eitherText
*Rule: a `StaticString` beside a view.* The value of `k if c else s.strip()`, where `k` is a `StaticString`,
is a view. When `k` is chosen it shows the text of `k`, which nothing can change.
:::

:::readable MojoGrimoire.Parse.BodyScope.keepSecond MojoGrimoire.Parse.BodyScope.literalChain?
*Definition: the second operand of a chain.* The second operand of a chain of
comparisons becomes a value of its own, even when the first comparison is
false: a variable at its last use moves into it, and any other place is copied.
A value that an operation made, and `b^`, stay as they are. A chain in which
every comparison is one of literals is a constant, and makes no such value.
:::

:::readable MojoGrimoire.Parse.TyEnv.findsForStatic MojoGrimoire.Parse.BodyScope.find
*Rule: finding a receiver.* A static method called through a value, `p.f(e)`,
does not use the value, but what finding $`p` runs does run, once, before the
arguments: the check of an index, a getter, a call. A value that a call gives
ends at once. A variable, and a field of one, run nothing: `x.f(e)` is
`S.f(e)`, also when `x` has no value yet, or none any more. A transfer does run:
`x^.f(e)` does not move $`x`, but it reads it, so $`x` must have a value, and must be one that may
be moved. When that is the last use of $`x`, it dies before the arguments run.
:::

:::readable MojoGrimoire.Parse.elementsOf
*Definition: the types of elements.* The elements of a literal expect the type
of the elements of the list or the array that it is to be, or each the type at
its place in a tuple.
:::

:::readable MojoGrimoire.Parse.apartFrom MojoGrimoire.Parse.BodyScope.giveArm MojoGrimoire.Parse.Expr.givenPlace MojoGrimoire.Parse.madeByCall
*Rule: the value of an arm.* An arm that names a place gives its value as an
assignment takes it: a variable at its last use moves, and any other place
is copied. This holds also where the conditional is only borrowed. The value
that a call or an operation makes in an arm, and one that converts, is moved
once into the value of the conditional. An arm that reads the variable which the conditional is assigned to is also made first and then moved, unless it reads
another field: in `h.a = h.a if c else h.b`, the copy of `h.b` is made in `h.a` itself.
Where both arms of an operation such as `x or y` name places, each gives a value too.
A pointer in an arm takes the type of the conditional, which may point to more, and so does a view.
:::

:::readable MojoGrimoire.Parse.BodyScope.armsTy MojoGrimoire.Parse.BodyScope.dropArm
*Rule: arms with no common type.* A conditional whose arms have no common type is an
error, and an error inside an arm comes before it. The arm `.a` is then still
a member of the type expected of it.
:::

:::readable MojoGrimoire.Parse.dryRun
*Rule: evaluating a comprehension.* A comprehension is a hidden variable and the
statements that it abbreviates, which run before the statement that holds it.
`[e for x in xs if c]` is
```
var h = X()
for x in xs:
    if c:
        h.append(e)
```

where `X` is the type that the comprehension builds. `{e for x in xs if c}` calls
`h.add(e)` instead, and `{k: v for x in xs if c}` is `h[k] = v`, which evaluates
the key before the value and gives a key that is there already the later value.
The clauses nest in the order of the text. An element, a key or a value `[]` is
`invalidType`, whatever is expected. The parameter of a call, an operand, an arm
of a conditional and the element of another comprehension expect no type.
:::

:::readable MojoGrimoire.Parse.BodyScope.elementTy
*Rule: a comprehension of views.* When $`e` is a view, or a list or an array of them, the list, the set or
the dictionary holds views whose type names the origin that $`e` has. A pointer, or a value of a struct with an
origin parameter, has the origin that the arguments of its call give it: with `def f(ref x: Int) -> Pointer[Int, origin_of(x)]`,
the elements of `[f(n) for i in range(2)]` point to `n`.
:::

```pins
MojoGrimoire.Parse.apartFrom 3479462044076353712

MojoGrimoire.Parse.Lowering 3543609504857354990

MojoGrimoire.Parse.LowerM 7275428072462822051

MojoGrimoire.Parse.BodyScope.emitBefore 15015681054241055662

MojoGrimoire.Parse.BodyScope.emit 2252423798304927725

MojoGrimoire.Parse.asBlock 8552253758788383092

MojoGrimoire.Parse.hiddenName 1428133267957771077

MojoGrimoire.Parse.BodyScope.heldValue 7175709301072156641

MojoGrimoire.Parse.BodyScope.typeOf 12840571249260478125

MojoGrimoire.Parse.BodyScope.keepSecond 16097748303618103375

MojoGrimoire.Parse.BodyScope.literalChain? 17061122898780990675

MojoGrimoire.Parse.elementsOf 4948928353019047182

MojoGrimoire.Parse.BodyScope.giveArm 8193951954309495943

MojoGrimoire.Parse.madeByCall 6748596588528376571

MojoGrimoire.Parse.BodyScope.armsTy 11723470156956630870

MojoGrimoire.Parse.BodyScope.dropArm 3455233165415477993

MojoGrimoire.Parse.dryRun 4306499214311671483

MojoGrimoire.Parse.BodyScope.assignTo 15105818386524008525

MojoGrimoire.Parse.valueConditional? 5051112216447248637

MojoGrimoire.Parse.BodyScope.typeInPlace? 7438687268286378183

MojoGrimoire.Parse.storesDirectly 2298272942665501581

MojoGrimoire.Parse.turnName 5501106500509250791

MojoGrimoire.Parse.elementName 2875228915077958482

MojoGrimoire.Parse.BodyScope.chooseView 4965505315358907369

MojoGrimoire.Parse.TyEnv.findsForStatic 5632103682097991013

MojoGrimoire.Parse.BodyScope.find 17811545027701690938

MojoGrimoire.Parse.BodyScope.elementTy 12406672842906915979

MojoGrimoire.Parse.ChosenArm 341117735198545607

MojoGrimoire.Parse.BodyScope.chosen 3830532923508616518

MojoGrimoire.Parse.BodyScope.giveBounds 1341715525989111097

MojoGrimoire.Parse.BodyScope.shownPlace 12044965024036218183

MojoGrimoire.Parse.Expr.givenPlace 9585454924078814206

MojoGrimoire.Parse.BodyScope.eitherText 15637877301305320288
```
