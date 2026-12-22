struct K(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __init__(out self, *, copy: Self):
        self.n = copy.n + 10
        print("copy", copy.n)

    def __deinit__(deinit self):
        print("del", self.n)


def f(b: K) -> K:
    try:
        return b
    finally:
        print("fin")
        return K(5)


def main():
    var b = K(1)
    var g = f(b)
    print("got", g.n)
    print(b.n)
    print("end")
