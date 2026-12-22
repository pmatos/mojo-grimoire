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
    var a: List[T] = [T(1), T(2)]
    var b: List[T] = [T(3), T(4)]
    var c: List[T] = [a[0], b[0]]
    print("end", c[0].n)
