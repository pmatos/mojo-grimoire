# A member that a struct lacks, used on `Self`

```
struct S:
    def k(self):
        _ = Self.zz


def main():
    pass
```

The compiler reports `Self.zz` as it reports the same member used on the
struct's name, as `unknownAttribute`. The specification reports
`unknownVariable`
([#1250](https://github.com/pmatos/mojo-grimoire/issues/1250)).
