## Adjacent string literals

```
def main():
    print("a" "b")
```

The compiler joins adjacent string literals and prints `ab`. The
specification expects `)` at the second literal and rejects the program.
The same gap occurs with `print('a' 'b')` or a mixture of single and
double quotes. With a comma between the literals, both print `a b`
([#1205](https://github.com/pmatos/mojo-grimoire/issues/1205)).
