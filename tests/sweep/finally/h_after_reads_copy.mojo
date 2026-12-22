struct K(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __init__(out self, *, copy: Self):
        self.n = copy.n + 10
        print("copy", copy.n)

    def __deinit__(deinit self):
        print("del", self.n)


def f(n: Int) -> K:
    var w = K(n)
    try:
        if n == 5:
            return w
    finally:
        print("fin")
    print("after", w.n)
    return K(9)


def main():
    var g = f(2)
    print("got", g.n)
    var h = f(5)
    print("got", h.n)
    print("end")
