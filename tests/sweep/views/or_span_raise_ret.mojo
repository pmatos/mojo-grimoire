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


def f(xs: List[T]) raises:
    var a = xs[1:]
    print(bad(1) + len(a))

def main():
    var xs: List[T] = [T(1), T(2)]
    try:
        f(xs)
    except e:
        print("caught")
    print("end")
