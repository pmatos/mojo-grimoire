def f(var x: Int) -> Int:
    try:
        print("try")
        return x^
    finally:
        print("fin")
        x = 9
        print("read", x)


def main():
    var g = f(1)
    print("got", g)
    print("end")
