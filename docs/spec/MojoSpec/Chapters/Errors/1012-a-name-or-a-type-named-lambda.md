# A name or a type named `lambda`

```
def main():
    var lambda: Int = 1
    print(lambda)
```

The compiler reads `lambda` followed by `:` as a lambda expression. Here
its first error is `typeMismatch`, "cannot implicitly convert
'AnyStruct[Int]' value to 'None' in return value", at line 2. In
`def f() -> lambda:` it reports the line after it, where the lambda's body
stands. The specification rejects `lambda` as a keyword in both, a syntax
error at the line of the word
([#1012](https://github.com/pmatos/mojo-grimoire/issues/1012)).
