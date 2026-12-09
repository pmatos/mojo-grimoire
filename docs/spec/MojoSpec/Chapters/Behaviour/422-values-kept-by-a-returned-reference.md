# Values kept by a returned reference

```
def f(var p: C):
    var l = C(7)
    var y = cfirst(p, l)    # cfirst returns a reference into its first argument
    print("after", y.id)
```

The compiler destroys the local `l` first and the kept parameter `p`
second: `cdel 7`, `cdel 1`. The specification destroys `p` first
([#422](https://github.com/pmatos/mojo-grimoire/issues/422)). A subscript
read late through a getter and passed as the origin argument of a call
that returns a reference lives, in the compiler, until the reference's
last use; the specification destroys it when the call returns
([#378](https://github.com/pmatos/mojo-grimoire/issues/378)).
