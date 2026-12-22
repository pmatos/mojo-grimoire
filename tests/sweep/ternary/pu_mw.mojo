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


def f(c: Bool, mut mx: T, mut my: T, var vx: T, var vy: T):
    var x = T(1)
    var y = T(2)
    print("s")
    use(mx if c else vy)
    print("v")
    var z = mx if c else vy
    print("z", z.n)
    take(mx if c else vy)
    print("end")
    print(x.n, y.n)


def main():
    var mx = T(23)
    var my = T(24)
    f(True, mx, my, T(25), T(26))
    print("--")
    f(False, mx, my, T(25), T(26))
