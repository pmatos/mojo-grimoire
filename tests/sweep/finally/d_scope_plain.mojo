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
    try:
        var i = K(4)
        print("try")
        return i
    finally:
        print("fin")


def main():
    var g = f()
    print("got", g.n)
    print("end")
