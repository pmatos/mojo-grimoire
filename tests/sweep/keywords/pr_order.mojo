struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        print("new", n)
        self.n = n

    def __init__(out self, *, copy: Self):
        print("copy", copy.n)
        self.n = copy.n * 10

    def __deinit__(deinit self):
        print("del", self.n)


def e(n: Int) -> Int:
    print("e", n)
    return n


def main():
    print(T(1).n, end=String(e(2)) + "\n", sep=String(e(3)))
