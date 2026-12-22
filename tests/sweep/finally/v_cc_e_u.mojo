struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __init__(out self, *, copy: Self):
        self.n = copy.n + 10
        print("copy", copy.n)

    def __deinit__(deinit self):
        print("del", self.n)


def f() -> T:
    var l: List[T] = [T(1)]
    try:
        print("try")
        return l[0]
    finally:
        print("fin")
        print("read", l[0].n)


def main():
    var g = f()
    print("got", g.n)
    print("end")
