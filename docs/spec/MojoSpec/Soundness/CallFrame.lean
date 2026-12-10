import VersoManual
import MojoGrimoire.Soundness.CallFrame
import MojoSpecSite.ReadableElab

open Verso.Genre Manual
open MojoSpecSite

#doc (Manual) "Calls and the cells of the caller" =>

:::moduleDocs (fingerprint := "4257879025332495279")
:::

A function body starts with its parameters as its only variables, each bound to a cell, so the only cells it may change are those of its parameters and the ones it allocates. The frame of a body lets two parameters share a cell only when both are `read` parameters, which the body never changes; a call gives each `read` parameter a cell apart from the others. A `read` or `var` parameter is in a new cell; a `mut` parameter is in the cell of the caller's variable passed to it, which the body may overwrite with another scalar of the same type. A struct parameter is in the cell of a temporary that the call made, which the body keeps whole. Every other cell of its caller keeps its contents across the call.

:::readable MojoGrimoire.Soundness.ScalarValue.unique MojoGrimoire.Soundness.Overwrites MojoGrimoire.Soundness.Confined (fingerprint := "13066370428259729200")
A complete scalar has one type. One store overwrites another, for some variables, when it is at least as large and every cell of the other keeps its contents, except that a cell of one of the variables that holds a scalar may come to hold another scalar of the same type. A run from some variables to others is confined when the store only grows, every cell of the old store that none of the starting variables names keeps its contents, and every variable added along the way lives in a cell that the old store did not have or, a reference bound with `ref`, in the cell of one of the starting variables.
:::

:::readable MojoGrimoire.Soundness.Overlaps MojoGrimoire.Soundness.Overlaps.root (fingerprint := "10453571303085838833")
*Definition: overlapping references.* Two references overlap when they are in the same cell and the path of one leads to a part of what the other reaches, so that a change through one may change what the other reaches. Two references at the roots of cells overlap when the cells are the same.
:::

:::readable MojoGrimoire.Soundness.Overwrites.refl MojoGrimoire.Soundness.Overwrites.scalar MojoGrimoire.Soundness.Overwrites.trans MojoGrimoire.Soundness.Overwrites.mono MojoGrimoire.Soundness.Overwrites.push MojoGrimoire.Soundness.Overwrites.outside (fingerprint := "8570874738591656081")
A store overwrites itself. A cell that holds a scalar holds a scalar of the same type in every store that overwrites its own, and a store that overwrites one that overwrites another overwrites that other. An overwrite for some variables is one for any variables that include them. Allocating a new cell overwrites nothing, and a cell that none of the variables names keeps its contents.
:::

:::readable MojoGrimoire.Soundness.Confined.refl MojoGrimoire.Soundness.Confined.ofOverwrites MojoGrimoire.Soundness.Confined.trans MojoGrimoire.Soundness.Confined.scope (fingerprint := "10387776740533973400")
A run that changes nothing is confined, and so is one that only overwrites cells of its variables. Two confined runs in a row are confined to the variables of the first, since the variables the first adds live in new cells or in cells of its starting variables. Leaving a scope forgets the variables it added.
:::

:::readable MojoGrimoire.Soundness.Confined.push MojoGrimoire.Soundness.Confined.alias MojoGrimoire.Soundness.Confined.set (fingerprint := "1135845165484865985")
Declaring a variable in a cell just past the end of the store is confined, and so is binding a reference in the cell of one of the variables, or writing the cell of one of the variables.
:::

:::readable MojoGrimoire.Soundness.Returns MojoGrimoire.Soundness.Returns.narrow MojoGrimoire.Soundness.ParamCells MojoGrimoire.Soundness.ParamCells.nil MojoGrimoire.Soundness.ParamCells.plain (fingerprint := "17165500079363809367")
A result is a value of a type when it is `None` for the type `None`, and a complete scalar for a scalar type; narrowing a result keeps its type. Variables bind the parameters of a function when there is one for each parameter, in order, under its name, at the root of a cell that holds a whole value of the parameter's type, a scalar or a struct, owned when the parameter is `var`; the cells of two of them overlap only when both are `read` parameters. No variables bind no parameters, and no variable that binds a parameter is a reference bound with `ref`.
:::

:::readable MojoGrimoire.Soundness.Borrowed MojoGrimoire.Soundness.Borrowed.suffix (fingerprint := "7916726758611698938")
*Definition: the cells of what the code does not own.* Every variable that the code does not own, a `read` or a `mut` parameter, holds a whole value of its type in the store, a scalar or a struct. A reference bound with `ref` is left out, since its referent may hold no value yet. What holds of an environment holds of each of its later parts.
:::

:::readable MojoGrimoire.Soundness.Confined.overwrites_bound (fingerprint := "966789546878145305")
A run confined to some variables, which leaves a whole value of its type in the cell of each variable it does not own, overwrites, for some outer variables, every store whose overwrite it started from, when each of its variables lies past the end of that store or is a variable it does not own, in the cell of an outer variable that held a scalar of its type there, and none of them is a reference bound with `ref`.
:::

:::readable MojoGrimoire.Soundness.ParamsApart MojoGrimoire.Soundness.ParamsApart.cons (fingerprint := "1780754571812044011")
*Definition: parameters apart.* Variables bound to the parameters of a function, in order, are apart when the cells of two of different names overlap only when both are `read` parameters. A new parameter bound in a cell that none of the others is in keeps them apart.
:::

:::readable MojoGrimoire.Soundness.SafeCalls MojoGrimoire.Soundness.SafeCalls.mono (fingerprint := "9945443222147979666")
Every function of a program is safe to call below some fuel when, at each smaller fuel, from any store and any variables that bind its parameters in that store, which two parameters share only when both are `read`, its body gives back a value of its result type, only grows the store, changes no cell of the store it starts from but those of the variables, and leaves a whole value of its type in the cell of each parameter it does not own, or runs out of fuel or stack, or stops at an index out of bounds. Safety below some fuel gives safety below any smaller fuel.
:::
