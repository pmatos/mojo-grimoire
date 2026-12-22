def f() -> List[Int]:
    var x: List[Int] = [1, 7]
    try:
        print("try")
        return x^
    finally:
        print("fin")
        print("read", x[0])


def main():
    var g = f()
    print("got", g[0])
    print("end")
