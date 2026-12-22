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


struct B(Movable):
    var a: T
    var b: T

    def __init__(out self, n: Int):
        self.a = T(n)
        self.b = T(n + 1)

    def get(ref self, n: Int) raises -> ref[self] T:
        print("get", n)
        if n > 1:
            raise Error("no")
        return self.a


def main():
    var x = B(1)
    var xs = List[T]()
    xs.append(T(7))
    try:
        xs[0] = x.get(2)
        print(xs[0].n)
    except e:
        print("caught", xs[0].n)
    print("end")
