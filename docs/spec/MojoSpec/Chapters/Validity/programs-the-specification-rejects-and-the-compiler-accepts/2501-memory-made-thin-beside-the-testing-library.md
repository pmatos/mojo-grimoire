## Memory made thin beside the testing library

```
from std.memory import alloc, dealloc, Layout
from std.testing import TestSuite


def main():
    var a = alloc(Layout[Int](length=2))
    var t = a^.into_thin()
    t.unsafe_ptr()[] = 4
    print(t.unsafe_ptr()[])
    dealloc(t^.unsafe_with_layout(Layout[Int](length=2)))
```

The program frees its memory, and the compiler prints `4`. The specification accepts it
without the import of `TestSuite`, and with that import rejects it as
`missingExplicitDestruction`
([#2501](https://github.com/pmatos/mojo-grimoire/issues/2501)).
