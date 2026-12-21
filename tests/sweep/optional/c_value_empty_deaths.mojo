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


def f(o: Optional[Int]) -> Int:
    var x = T(1)
    var y = T(2)
    var n = o.value()
    print("in", x.n)
    return n


def main():
    print(f(None))
