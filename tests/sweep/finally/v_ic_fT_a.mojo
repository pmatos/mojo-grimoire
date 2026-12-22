@fieldwise_init
struct T(ImplicitlyCopyable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


@fieldwise_init
struct H(Movable):
    var t: T


def f() -> T:
    var h = H(T(1))
    try:
        print("try")
        return h.t^
    finally:
        print("fin")
        h.t = T(9)
        print("read", h.t.n)


def main():
    var g = f()
    print("got", g.n)
    print("end")
