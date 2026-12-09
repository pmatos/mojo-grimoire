# A struct cycle through a list (D-0006)

```
struct Node(Movable):
    var children: List[Node]
    def __init__(out self):
        self.children = List[Node]()
```

The compiler rejects `Node` with "has non-'Deinitable' type", and accepts
it once `Node` declares a `__deinit__`. The specification accepts every
cycle of structs with a list on it, since a list has a fixed size, and
rejects a cycle with no list as `recursiveStruct`.
