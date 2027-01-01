# Feature: expressions as targets

Part of the feature of #1810
([process-rule-loop.md](../../../docs/decisions/process-rule-loop.md)). What may
stand left of an `=`, after `var` and `ref`, and between `for` and `in`:
`var f(x) = 3`, `{x=a} = p`, `var p.x: Int`.
[list-targets](../list-targets/README.md) holds the patterns in brackets.

## Rule

1. **A target is an expression.** A place that exists already, as a field, an
   element or what a call finds, is stored into. `var` and `ref` declare the
   names that stand alone in the target or in its parentheses and brackets.
   They mean nothing to a place that exists already: `var p.x = 3`,
   `var g(n) = 3` and `ref g(n) = m` are valid (`va_call*`, `rf_call*`, `ex_*`).
   Inside a call, braces or an operator a name is read, not declared
   (`va_br*`, `of_*`).
2. **When a call finds its place.** Without a word the call runs before the
   value, and with `var` or `ref` after it, in a pattern where its part is
   reached. The index of a subscript is always read before the value, and an
   augmented assignment finds its target first (`ra_*`).
3. **A target that finds no place**, as `1`, `a + 1`, `{x=a}` or a call that
   gives a value, rejects the program. Which error is first depends on where it
   stands:
   - a call on its own: what is wrong in it, then `immutablePlace`, then the
     value (`as_call*`);
   - with `var` or `ref`: the value, then what is wrong in the target, then an
     error with no class of its own (`va_*`, `rf_*`);
   - in braces: the value, then what is wrong in it, then `immutablePlace`
     (`as_br*`);
   - in a tuple: the value, `typeMismatch` when it is no tuple, then the whole
     target is read as a value, in which `_` is an `unknownVariable`, then
     `immutablePlace`. This comes before a wrong length, but not where the
     pattern declares names: then the first name has no type, `invalidType`
     (`oa_*`). A call among the parts that gives a value is found before the value on
     the right, so what is wrong in it is first, and `immutablePlace` next (`place4_*`);
   - in brackets: the value, what is wrong in the part, `raisingCall` where no
     error may be raised, then `immutablePlace` (`ob_*`).
4. **With no `=`** a target after `var` is only declared. `var (a, b): Tuple[X, Y]`
   declares each name with its type, `var [a]: T` declares nothing, and
   `var p.x: T` and `ref a: Int` are valid. A type that is no tuple is a
   `typeMismatch` for a tuple of names. Without a type, `var (a, b)` is
   `invalidType`, and the names of `var [a, b]` are read (`na_*`, `oc_*`,
   `pe_*`).
5. **In a `for`**, also that of a comprehension, the iterable is checked first, then the target in the same way,
   but a part that finds no place comes before the length of a pattern in
   brackets (`fr_*`, `od_*`, `pf_*`). A tuple in which a part finds no place, or reads a name
   that the pattern declares before it, is one value. Its parts are read in the order of the text, where
   such a name is a value of no known type, `_` is an `unknownVariable`, and a tuple in it that only
   declares names is `noMatchingInit` (`place1_*`, `place2_*`, `place5_*`, `place6_*`). A tuple in the pattern has
   to fit its part of the element first.
   A constant of compile time may be an index in a target, but is no target (`constant*`).
6. After `case p:` on the same line stands a statement, so `case x: Int: f()`
   is the target `Int` with the type `f()`, which is `valueAsType` (`ty_*`).

## Where the model is behind

- A call in a chain after `var` (`ra_19`, `ra_20`), and a named type of a tuple (`pe_5`) are
  not read as such.
- The iterable of a `for ref` is a new value (`od_7` to `od_9`, `pf_11`).
- `:=` to the name of a function or a type of the library or to `__mlir_type` declares no variable: `immutablePlace` (`wn_*`, found in #2505).
- A generic function with a name of the pattern as its argument (`place2_a4`).

`for [f(x), a] in xs` over a list of lists makes the pinned compiler crash, as
[list-targets](../list-targets/README.md) says, so it is not recorded.
