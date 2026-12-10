# A second main with parameters

```
def main():
    print(1)

def main(x: Int):
    print(x)
```

The compiler reports that `main()` does not accept arguments, whichever
of the two declarations comes first. The specification reports `noMain`
for a `main` of any shape but no parameters and no result, and so for
this program when the `main` with a parameter comes first; when it comes
second, as here, the specification reports `duplicate`
([#852](https://github.com/pmatos/mojo-grimoire/issues/852)).
