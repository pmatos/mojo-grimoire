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


def f(c: Bool, var vx: T, var vy: T):
    var x = T(1)
    var y = T(2)
    print("s")
    use(vx if c else vy)
    print("v")
    var z = vx if c else vy
    print("z", z.n)
    take(vx if c else vy)
    print("end")
    print(x.n, y.n)


def main():
    f(True, T(25), T(26))
    print("--")
    f(False, T(25), T(26))
