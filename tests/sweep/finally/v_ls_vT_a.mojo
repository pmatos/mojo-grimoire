def f(var x: List[Int]) -> List[Int]:
    try:
        print("try")
        return x^
    finally:
        print("fin")
        x = [9, 7]
        print("read", x[0])


def main():
    var g = f([1, 7])
    print("got", g[0])
    print("end")
