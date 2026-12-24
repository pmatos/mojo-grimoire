## A type or a case used as a value

```
union U:
    case one(Int)
    case nil()


def main():
    var k = U.nil
    match Int:
        case _:
            print("b")
```

The compiler takes a case without its call for a function, and a type for a
value that a `match` can ask for, and prints `b`. The specification rejects
both as `unknownVariable`
([#1810](https://github.com/pmatos/mojo-grimoire/issues/1810)).
