def f() -> String:
    var x: String = String("s1")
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
