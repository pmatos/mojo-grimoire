def take(var a: List[Int]):
    print("take", a[0])


def f(var x: List[Int]) -> List[Int]:
    try:
        print("try")
        return x^
    finally:
        print("fin")
        take(x^)


def main():
    var g = f([1, 7])
    print("got", g[0])
    print("end")
