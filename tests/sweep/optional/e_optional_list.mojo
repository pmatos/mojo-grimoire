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


def main():
    var o: Optional[List[T]] = List[T]()
    o.value().append(T(1))
    o.value().append(T(2))
    print("s", len(o.value()))
    print("e")
