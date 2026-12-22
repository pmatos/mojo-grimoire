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


def main():
    var t = (T(1), 1)
    t = (T(t[1] + 1), t[1] + 1)
    print(t)
    t[0] = t[0]
    print(t)
