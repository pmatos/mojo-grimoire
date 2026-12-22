def f() -> Bool:
    var x: Bool = True
    try:
        print("try")
        return x^
    finally:
        print("fin")
        print("read", x)


def main():
    var g = f()
    print("got", g)
    print("end")
