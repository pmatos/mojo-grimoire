def f() -> Int:
    var y: Int = 1
    ref x = y
    try:
        print("try")
        return x
    finally:
        print("fin")
        print("read", x)


def main():
    var g = f()
    print("got", g)
    print("end")
