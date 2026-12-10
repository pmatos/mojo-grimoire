# A while loop that reassigns what its test reads (D-0015, provisional)

```
def main():
    var a = Res(1, True)    # Res prints its id when destroyed
    var i = 0
    while a.go:
        a = Res(10 + i, i < 1)
        i += 1
    print("after", i)
```

The compiler destroys each value assigned in the body twice, and the next
test reads a destroyed value. The specification destroys each value once,
after the test's last read of it: `drop 1`, `drop 10`, `drop 11`,
`after 2`.
