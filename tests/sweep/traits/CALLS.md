# Traits: `Sized`, `Some[K]` and calls

Points 10 to 13 of the rule in [README.md](README.md), found with compile-time
code (#1814). They explain the recorded result of every probe `sz_*`, `sg_*`,
`sm_*` and `gl_*`.

10. **`Sized`.** `len(x)` of a value of a struct that conforms to `Sized`
    calls its `__len__`, once, and a temporary or a last use dies right after
    that call (`sz_len`, `sz_temporary`, `sz_transfer`, `sz_field`,
    `sz_condition`). The struct has to say `Sized`, itself or through a trait
    (`sz_inherited`; `sz_undeclared` is `noMatchingInit`), and then needs a
    `__len__(self) -> Int` that reads `self` and does not raise, else it is
    `traitConformance` (`sz_missing`, `sz_mut`, `sz_raises`, `sz_uint`,
    `sz_static`). A type parameter with the bound `Sized` has `len` and
    `__len__` (`sz_bound*`). A list and a range meet the bound; a `String`
    does not (`sz_bound_library`, `sz_bound_range`, `sz_bound_string`).

11. **A static method with type parameters** follows the rule of a generic
    function, called through the struct (`sg_*`).

12. **`Some[K]`.** A parameter `x: Some[K]` is one of a type parameter without
    a name, with the bound `K`, or `K & L`: two such parameters may have two
    types (`sm_two`), the body knows only the bound (`sm_body`,
    `sm_no_deinit`), and only the argument gives the type, never the brackets
    of the call (`sm_explicit*` are `arityMismatch`, `sm_with_param`).

13. **Elements that give a type parameter.** A parameter `xs: List[T]` or
    `Array[T, 2]` takes `T` from the elements of its argument, at any depth
    (`gl_*`). As in point 6, a second argument must have the type that the
    first gives (`gl_mismatch`).
