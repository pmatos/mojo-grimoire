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


def g(c: Bool) raises -> Optional[T]:
    var o: Optional[T] = T(1)
    if c:
        raise Error("no")
    return o


def main():
    for c in [False, True]:
        try:
            var o = g(c)
            print("got", o.value().n)
        except e:
            print("caught", e)
