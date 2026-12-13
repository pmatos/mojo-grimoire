# Malformed constructs at file scope

```
def g():
    print(1 +)

async x

def main():
    print(1)
```

The compiler reports line 6, "identifier may not appear at the start of the
line". The specification reports the line of `async x`, line 4. The two
also differ for a `def` whose name is on the next line, for `import` alone
and `from x`, for `;` after a `comptime` constant, for a line that starts
with `(` or `raises`, and for an indented line after `return`
([#1206](https://github.com/pmatos/mojo-grimoire/issues/1206)).
