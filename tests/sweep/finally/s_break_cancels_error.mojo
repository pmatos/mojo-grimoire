def bad() raises -> Int:
    print("raise")
    raise Error("e")


def f() raises -> Int:
    for i in range(3):
        try:
            _ = bad()
        finally:
            print("fin", i)
            break
    return 9


def main() raises:
    print("got", f())
