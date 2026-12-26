import VersoManual
import MojoGrimoire.Comptime.EqualForOneType
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Declarations that a type makes the same: readable blocks" =>

:::moduleDocs
:::

:::readable MojoGrimoire.Comptime.equalMark MojoGrimoire.Comptime.isOwnParameter MojoGrimoire.Comptime.tellsAll MojoGrimoire.Comptime.mayBecome MojoGrimoire.Comptime.equalPlaces MojoGrimoire.Comptime.withEqualMarks
*Rule: two methods that a type makes the same.* `Box` has two methods `put`, and in `Box[Int]` both take an `Int`:

```
struct Box[E: Copyable & Deinitable]:
    def put(self, x: Int):
        print("an Int")

    def put(self, x: Self.E):
        print("an E")

    def fill(self, x: Self.E):
        self.put(x)
```

For a `b` of the type `Box[Int]`, `b.put(3)` prints `an Int`, and `b.fill(3)` prints `an E`: the call in
`fill` is chosen where `x` has the type `E`. The same holds for two initializers. A method that a trait
asks for or that the language calls, such as `__getitem__`, has no such partner.
:::

```pins
MojoGrimoire.Comptime.equalMark 8268530611003635557

MojoGrimoire.Comptime.isOwnParameter 16779724430819555445

MojoGrimoire.Comptime.tellsAll 5348544585672402166

MojoGrimoire.Comptime.mayBecome 16962631378965291479

MojoGrimoire.Comptime.equalPlaces 13289805796779942404

MojoGrimoire.Comptime.withEqualMarks 3307912630354106973
```
