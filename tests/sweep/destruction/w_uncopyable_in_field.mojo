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


struct W(Movable, Writable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)

    def write_to(self, mut w: Some[Writer]):
        print("write", self.n)
        w.write("W", self.n)


@fieldwise_init
struct B(Writable):
    var l: List[W]


def main():
    var b = B([W(1)])
    print("s")
    print(b)
