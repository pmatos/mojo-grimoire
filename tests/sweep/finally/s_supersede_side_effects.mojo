struct K(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __init__(out self, *, copy: Self):
        self.n = copy.n + 10
        print("copy", copy.n)

    def __deinit__(deinit self):
        print("del", self.n)


def f() -> K:
    var a = K(1)
    try:
        return K(a.n + 1)
    finally:
        print("fin")
        return K(5)


def main():
    var g = f()
    print("got", g.n)
    print("end")
