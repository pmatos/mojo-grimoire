def f() -> Int:
    var x: Int = 1
    try:
        print("try")
        return x^
    finally:
        print("fin")
        x = 9
        print("read", x)


def main():
    var g = f()
    print("got", g)
    print("end")
