# `print` with `flush=True` to a file (D-0045, provisional)

```
def main() raises:
    var f = open("a.txt", "rw")
    f.write("abcdef")
    _ = f.seek(1)
    print(end="", file=f, flush=True)
    print(f.read(2))
    _ = f.seek(0)
    f.write("X")
    _ = f.seek(0)
    print(f.read())
```

With `flush=True` the compiler's `print` moves the position of the file to its
end and makes every later write append, so the program prints an empty line and
`abcdefX`. In the specification a `print` holds nothing back, so flushing it
changes nothing, and the program prints `bc` and `Xbcdef`. The same holds for
every number of the open file, and for the number 1 when it is such a file. A
file opened with the mode `"a"`, or for reading only, is no different in the two.
