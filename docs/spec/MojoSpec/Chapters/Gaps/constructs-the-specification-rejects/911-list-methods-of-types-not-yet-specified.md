## List methods of types not yet specified

```
def main():
    var xs: List[Int] = [1, 2, 3]
    print(xs.try_index(2))
```

The compiler's `List` has methods that take or give types the
specification does not define yet: `index`, which raises, `try_index`, an
`Optional`, the iterators of `__iter__` and `__reversed__`, `__hash__`,
`write_to`, `write_repr_to`, `byte_length`, `unsafe_ptr`,
`unsafe_take_allocation`, slices, the keyword form of `resize`, and the
private methods and fields such as `_len`. Whether the specification marks
them outside the subset until their types come waits for a ruling
([#911](https://github.com/pmatos/mojo-grimoire/issues/911)).
