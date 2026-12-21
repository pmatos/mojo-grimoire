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

    def bump(mut self):
        self.n += 10


def f(c: Bool):
    var o: Optional[T] = None
    if c:
        o = T(1)
        print("then")
    print("m")
    if o:
        print("full", o.value().n)
    print("out")


def main():
    f(True)
    f(False)
