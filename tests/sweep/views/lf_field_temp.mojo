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


@fieldwise_init
struct H(Movable):
    var l: List[T]
    var t: T

def mk() -> H:
    return H([T(1)], T(2))

def main():
    print("go")
    var a = mk().l[0:]
    print("mid")
    print(a[0].n)
    print("end")
