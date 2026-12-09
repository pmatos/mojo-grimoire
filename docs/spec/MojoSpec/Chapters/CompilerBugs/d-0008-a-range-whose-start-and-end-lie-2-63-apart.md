# A range whose start and end lie 2^63 apart (D-0008, provisional)

```
def main():
    print(List[Int](range(-1, 9223372036854775807, 9223372036854775807)))
```

The compiler aborts while it reserves the list's size, which overflows.
The specification builds the list, `[-1, 9223372036854775806]`.
