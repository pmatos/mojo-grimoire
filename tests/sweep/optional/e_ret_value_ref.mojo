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


def f(ref o: Optional[T]) -> ref[o] T:
    return o.value()


def main():
    var o: Optional[T] = T(1)
    f(o).bump()
    print("e", o.value().n)
