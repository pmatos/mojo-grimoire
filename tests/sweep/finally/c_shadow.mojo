def f() -> Int:
    var x = 1
    try:
        var x = 2
        print("in", x)
        return x
    finally:
        print("read", x)


def main():
    print("got", f())
    print("end")
