

@fieldwise_init
struct H(Movable):
    var t: List[Int]


def take(var a: List[Int]):
    print("take", a[0])


def f() -> List[Int]:
    var h = H([1, 7])
    try:
        print("try")
        return h.t^
    finally:
        print("fin")
        take(h.t^)


def main():
    var g = f()
    print("got", g[0])
    print("end")
