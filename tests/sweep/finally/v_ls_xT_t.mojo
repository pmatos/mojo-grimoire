def take(var a: List[Int]):
    print("take", a[0])


def f() -> List[Int]:
    var x: List[Int] = [1, 7]
    try:
        print("try")
        return x^
    finally:
        print("fin")
        take(x^)


def main():
    var g = f()
    print("got", g[0])
    print("end")
