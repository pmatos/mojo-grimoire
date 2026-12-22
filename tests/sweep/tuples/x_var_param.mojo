struct T(ImplicitlyCopyable, Writable):
    var n: Int

    def __init__(out self, n: Int):
        print("new", n)
        self.n = n

    def __init__(out self, *, copy: Self):
        print("copy", copy.n)
        self.n = copy.n + 100

    def __deinit__(deinit self):
        print("del", self.n)

    def write_to(self, mut w: Some[Writer]):
        w.write("T", self.n)


def add(var t: Tuple[T, Int], n: Int) -> Tuple[T, Int]:
    t[1] += n
    return t^


def main():
    var a = (T(1), 5)
    var b = add(a, 2)
    print(a[1], b[1])
    var c = add(b^, 3)
    print(c)
