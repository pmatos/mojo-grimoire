

@fieldwise_init
struct H(Movable):
    var t: Int


def f() -> Int:
    var h = H(1)
    try:
        print("try")
        return h.t^
    finally:
        print("fin")
        h.t = 9
        print("read", h.t)


def main():
    var g = f()
    print("got", g)
    print("end")
