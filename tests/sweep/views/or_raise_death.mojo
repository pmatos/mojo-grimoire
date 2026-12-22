struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        print("new", n)
        self.n = n

    def __init__(out self, *, copy: Self):
        print("copy", copy.n)
        self.n = copy.n + 100

    def __deinit__(deinit self):
        print("del", self.n)


def bad(n: Int) raises -> Int:
    print("bad", n)
    if n > 0:
        raise Error("no")
    return n


def main():
    var xs: List[T] = [T(1), T(2)]
    print("go")
    try:
        var a = xs[bad(0):]
        _ = bad(1)
        print(len(a))
    except e:
        print("caught")
    print("end")
