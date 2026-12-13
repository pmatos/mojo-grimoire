# A name or a type named `lambda`

```
def main():
    var lambda: Int = 1
    print(lambda)
```

The compiler reads `lambda` followed by `:` as a lambda expression. Here
its first error is `typeMismatch`, "cannot implicitly convert
'AnyStruct[Int]' value to 'None' in return value", at line 2. The
specification excludes lambda expressions and gives a syntax error on
that line. The same difference occurs for `var lambda: Int` and
`ref lambda: Int = x`. For `def f() -> lambda:` followed by an indented
`return 1`, both give a syntax error on the line of `return`
([#1012](https://github.com/pmatos/mojo-grimoire/issues/1012)).
