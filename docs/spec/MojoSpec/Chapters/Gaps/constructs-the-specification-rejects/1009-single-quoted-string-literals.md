## Single-quoted string literals

```
def main():
    print('a')
```

The compiler reads a string literal between single quotes, and prints
`a`. The specification reads string literals only between double quotes,
and rejects the program
([#1009](https://github.com/pmatos/mojo-grimoire/issues/1009)).
