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
     (`oa_*`);
   - in brackets: the value, what is wrong in the part, `raisingCall` where no
     error may be raised, then `immutablePlace` (`ob_*`).
4. **With no `=`** a target after `var` is only declared. `var (a, b): Tuple[X, Y]`
   declares each name with its type, `var [a]: T` declares nothing, and
   `var p.x: T` and `ref a: Int` are valid. A type that is no tuple is a
   `typeMismatch` for a tuple of names. Without a type, `var (a, b)` is
   `invalidType`, and the names of `var [a, b]` are read (`na_*`, `oc_*`,
   `pe_*`).
5. **In a `for`** the iterable is checked first, then the target in the same way,
   but a part that finds no place comes before the length of a pattern in
   brackets (`fr_*`, `od_*`, `pf_*`).
6. After `case p:` on the same line stands a statement, so `case x: Int: f()`
   is the target `Int` with the type `f()`, which is `valueAsType` (`ty_*`).

## Where the model is behind

- Operators as the target of a `for`, as in `for -a in xs`, are not read
  (`od_13`, `od_15`, `pf_6`), nor are the places of a comprehension (`pf_12` to
  `pf_14`), a call in a chain after `var` (`ra_19`, `ra_20`), and a named type of
  a tuple (`pe_5`).
- Braces with names that are no target are outside the subset (`of_1`, `of_6`
  to `of_12`).
- `var a` where `a` exists already is reported as the second declaration before
  the missing type (`na_13`, `ra_24`).
- A part that is a new value of a struct is stored into on its own, not read
  with the whole tuple (`oa_38`).
- The iterable of a `for` is an unknown name (`fr_12`, `od_3`, #1597), or a new value
  under `for ref` (`od_7` to `od_9`, `pf_11`).
- A line after the `:` of a `case` that has an error behind a complete statement
  (`ty_*`, #1600).
- The other programs in `behind.json` get another error class.

`for [f(x), a] in xs` over a list of lists makes the pinned compiler crash, as
[list-targets](../list-targets/README.md) says, so it is not recorded.
