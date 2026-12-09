import VersoManual
import MojoGrimoire.Core.Program
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

/-!
The readable blocks of the section that renders `MojoGrimoire.Core.Program`
(ADR-2026-11-15-2030). Each block explains declarations of that module and
pins their fingerprint; the build fails when the Lean changes under it.
-/

#doc (Manual) "Functions, structs and programs: readable blocks" =>

:::moduleDocs (fingerprint := "12193558539276172587")
:::

The declarations of the core calculus: functions, structs and programs.

A struct declares its fields, whether its values can be copied, and its
lifecycle methods. Every struct can be moved: Mojo synthesizes a move
initializer for a struct that declares no conformance, and the core
calculus has no immovable struct. Copy and move initializers are always
the synthesized ones.

:::readable MojoGrimoire.Core.Param (fingerprint := "15254264730588750988")
*Definition: parameters.* A parameter $`c~x : t` has a convention $`c`, a
name $`x` and a type $`t`.
:::

:::readable MojoGrimoire.Core.FunDecl (fingerprint := "15043811440320529459")
*Definition: functions.* A function
$`\mathsf{def}~f(c_1~x_1 : t_1, \dots, c_n~x_n : t_n) \to t : s^*` has a
name $`f`, parameters, a result type $`t` and a body $`s^*`. A function that
returns nothing has the result type $`\mathsf{None}`. A function may return
a reference instead of a value, Mojo's
$`\to \mathsf{ref}~[x_1, \dots, x_k]~t`: its origin names the parameters
whose values the reference may point into.

A method is a function whose first parameter is $`\mathsf{self}`, and an
initializer a method whose $`\mathsf{self}` has the convention
$`\mathsf{out}`.
:::

:::readable MojoGrimoire.Core.FunDecl.resultOut (fingerprint := "18215110685430982011")
*Definition: the result of an `out` parameter.* A function's result is
also its `out` parameter other than the `self` of a method: the location
the caller passes becomes the value the call returns. `resultOut` is that
parameter, if there is one.
:::

:::readable MojoGrimoire.Core.Copying (fingerprint := "6297036913896180406")
*Definition: copying.* How the values of a struct can be copied:

```grammar MojoGrimoire.Core.Copying
\kappa
none      \mathsf{none}
explicit  \mathsf{Copyable}
implicit  \mathsf{ImplicitlyCopyable}
```

A value that is $`\mathsf{Copyable}` can be copied with
$`p.\mathsf{copy}()`, and one that is $`\mathsf{ImplicitlyCopyable}` also
wherever it is read as a value. Every struct can be moved: Mojo synthesizes
a move initializer for a struct that declares no conformance.
:::

:::readable MojoGrimoire.Core.StructDecl (fingerprint := "7799619536509861953")
*Definition: structs.* A struct declaration has:

* a name $`S`, and fields $`(f : t)^*`;
* how its values can be copied;
* whether it is `@fieldwise_init`, in which case $`S(e^*)` initializes its
  fields from its arguments, in order;
* an optional initializer $`\mathsf{\_\_init\_\_}(\mathsf{out}~\mathsf{self}, \dots)`;
* the body of an optional destructor
  $`\mathsf{\_\_deinit\_\_}(\mathsf{deinit}~\mathsf{self})`, also written
  $`\mathsf{\_\_del\_\_}`, its older name;
* its other methods;
* the initializers it declares before the last, which nothing calls: two
  initializers are overloads, outside the subset, or an invalid pair;
  only the check for a repeat of the synthesized initializer reads
  them. The destructor declarations follow them, in source order, and
  `deinitDecls` gives them; a struct that makes two is invalid;
* whether it declares `TrivialRegisterPassable`, in which case its values
  are used by value, as an $`\mathsf{Int}`'s are.

Copy and move initializers are always the ones Mojo synthesizes.
:::

:::readable MojoGrimoire.Core.StructDecl.deinitDecls (fingerprint := "16812478990924822045")
*Definition: destructor declarations.* The destructor declarations of a
struct, `__deinit__` and its older name `__del__`, in source order. A
struct makes at most one: a second declaration is invalid.
:::

:::readable MojoGrimoire.Core.Member MojoGrimoire.Core.Decl (fingerprint := "16020552063474706497")
*Definition: the order of declarations.* Where a declaration stands in the
source:

```grammar MojoGrimoire.Core.Member
m
field   \mathsf{field}~i
init    \mathsf{\_\_init\_\_}
deinit  \mathsf{\_\_deinit\_\_}
method  \mathsf{method}~i
```

```grammar MojoGrimoire.Core.Decl
d
func    \mathsf{function}~i
struct  \mathsf{struct}~i~m^*
```

A member of a struct is its $`i`-th field, its initializer, its destructor
or its $`i`-th other method. A declaration of a program is its $`i`-th
function, or its $`i`-th struct with the order of its members. Some
errors of a program are reported in the order of the source.
:::

:::readable MojoGrimoire.Core.Program (fingerprint := "1897037947152094274")
*Definition: programs.* A program is a list of structs and a list of
functions, with the order of its declarations in the source, which is
empty for a program that has no source. It runs
by calling the function $`\mathsf{main}`. Two programs are equal when
their structs, functions and order of declarations are.
:::

:::readable MojoGrimoire.Core.StructDecl.defaultMembers MojoGrimoire.Core.completeIndices MojoGrimoire.Core.completeIndices_perm MojoGrimoire.Core.StructDecl.completeMembers MojoGrimoire.Core.Program.completeOrder MojoGrimoire.Core.Program.declOrder (fingerprint := "16290021954522984110")
*Definition: the order of a program.* A complete order lists every
function, struct, field and method by its index exactly once, with one
entry for each defined initializer and destructor. Each group's indices
are a permutation of the indices in bounds. Only the last explicit
initializer has an entry when it replaces an earlier one.

A complete recorded order preserves the positions the program supplied.
A missing, repeated or out-of-range entry anywhere selects the full
default order for all declarations. This order visits the structs
and then the functions, with each struct's fields, initializer,
destructor and methods in that order. An empty order uses the same
default.
:::

:::readable MojoGrimoire.Core.deinitDecl (fingerprint := "824444876881085203")
*Definition: destructors.* A destructor is the function
$`\mathsf{\_\_deinit\_\_}(\mathsf{deinit}~\mathsf{self})` of its
struct that returns nothing.
:::
