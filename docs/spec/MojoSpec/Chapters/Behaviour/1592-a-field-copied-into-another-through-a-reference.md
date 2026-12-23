# A field copied into another through a reference

```
def main():
    var h = H(3)      # H has two fields x and y, whose values print
    h.y = T(41)
    ref r = h.x
    r = h.y
    print("end")
```

The compiler destroys the old `h.x`, copies `h.y` into it and destroys both
fields before it prints `end`. The specification destroys `h.y` once it is
copied, and then gets stuck destroying what is left of `h`. The assignment
`h.x = h.y` is defined
([#1592](https://github.com/pmatos/mojo-grimoire/issues/1592)).
