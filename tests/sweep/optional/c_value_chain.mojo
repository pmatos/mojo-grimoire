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


@fieldwise_init
struct S(ImplicitlyCopyable):
    var o: Optional[T]


def main():
    var s = S(T(1))
    print("s", s.o.value().n)
    s.o.value().n = 5
    print("e", s.o.value().n)
