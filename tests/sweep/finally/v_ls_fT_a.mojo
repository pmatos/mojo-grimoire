

@fieldwise_init
struct H(Movable):
    var t: List[Int]


def f() -> List[Int]:
    var h = H([1, 7])
    try:
        print("try")
        return h.t^
    finally:
        print("fin")
        h.t = [9, 7]
        print("read", h.t[0])


def main():
    var g = f()
    print("got", g[0])
    print("end")
