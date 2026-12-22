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


def f(p: Pointer[mut=True, T, _], c: Bool) raises:
    if c:
        raise Error("bad")


def main() raises:
    var a = T(1)
    var p = Pointer(to=a)
    try:
        f(p, True)
        print(p[].n)
    except e:
        print("caught")
    print("end")
