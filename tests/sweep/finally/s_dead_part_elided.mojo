struct K(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __init__(out self, *, copy: Self):
        self.n = copy.n + 10
        print("copy", copy.n)

    def __deinit__(deinit self):
        print("del", self.n)


@fieldwise_init
struct H(Movable):
    var t: K


def f() -> K:
    var h = H(K(1))
    try:
        print("try")
        return h.t
    finally:
        print("fin")
        return K(5)


def pick(ref h: H) -> ref [h] K:
    print("pick")
    return h.t


def g() -> K:
    var h = H(K(1))
    try:
        print("try")
        return pick(h)
    finally:
        print("fin")
        return K(5)


def main():
    var a = f()
    print(a.n)
    var b = g()
    print(b.n)
    print("end")
