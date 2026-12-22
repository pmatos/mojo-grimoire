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


def three(var a: T, var b: T, var c: T):
    print("three", a.n, b.n, c.n)


def main():
    var x = T(1)
    var y = T(2)
    three(x, y, x)
    print("end", y.n)
