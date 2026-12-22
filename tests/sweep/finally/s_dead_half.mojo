struct K(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __init__(out self, *, copy: Self):
        self.n = copy.n + 10
        print("copy", copy.n)

    def __deinit__(deinit self):
        print("del", self.n)


def f(b: K, k: Int) -> K:
    try:
        return b
    finally:
        print("fin")
        if k == 1:
            return K(5)


def main():
    var b = K(1)
    var g = f(b, 1)
    print("got", g.n)
    var h = f(b, 0)
    print("got", h.n)
    print(b.n)
    print("end")
