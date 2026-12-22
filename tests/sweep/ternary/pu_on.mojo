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

    def bump(mut self):
        self.n += 10


def use(t: T):
    print("use", t.n)


def take(var t: T):
    print("take", t.n)


def f(c: Bool, ox: T, oy: T):
    var x = T(1)
    var y = T(2)
    var d = True
    print("s")
    use(ox if c else (y if d else x))
    print("v")
    var z = ox if c else (y if d else x)
    print("z", z.n)
    take(ox if c else (y if d else x))
    print("end")
    print(x.n, y.n)


def main():
    var ox = T(21)
    var oy = T(22)
    f(True, ox, oy)
    print("--")
    f(False, ox, oy)
