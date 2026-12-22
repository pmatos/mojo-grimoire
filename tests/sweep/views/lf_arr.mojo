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


def at(n: Int) -> Array[T, 2]:
    print("at", n)
    return [T(n), T(n + 1)]


def main():
    print("go")
    var a = at(1)[1:]
    print("mid")
    print(a[0].n)
    print("end")
