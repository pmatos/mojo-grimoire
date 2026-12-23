struct T(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n
        print("init", n)

    def __deinit__(deinit self):
        print("del", self.n)


def main():
    var a = T(1)
    var b = T(2)
    print(a.n, b.n)
    print("w")
    var p: Pointer[T, origin_of(a, b)] = Pointer(to=b)
    print("x")
    a = T(41)
    print(p[].n)
