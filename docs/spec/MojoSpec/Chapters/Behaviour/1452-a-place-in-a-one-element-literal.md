# A place in a one-element literal beside a subscript read late

```
def main():
    var r = R()         # R declares __getitem__ and __setitem__
    var k = 1           # the getter adds one to its mut argument
    two([k], r[k])
```

The compiler reads `k` before it calls the getter, and prints `1 2`. The
specification reads it after the getter, and prints `2 2`. The same holds
for the arguments of a method, `print` and `range`. The methods of a list
read it as the compiler does, but reject `xs.insert([xs[0]], m[xs])`, which
the compiler runs, when the getter of `m` changes `xs`
([#1452](https://github.com/pmatos/mojo-grimoire/issues/1452)).
