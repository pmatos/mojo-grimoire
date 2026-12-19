struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        print("new", n)
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)

    def show(self):
        print("show", self.n)

    def bump(mut self):
        self.n += 100
        print("bump", self.n)

    def pair(self, o: T):
        print("pair", self.n, o.n)


def use(t: T):
    print("use", t.n)


struct S(Movable):
    var a: T
    var b: T

    def __init__(out self, k: Int):
        if k < 0:
            self.a = T(5)
            self.b = T(6)
            return
        self.a = T(1)
        if k > 0:
            self.b = T(2)
            print("early")
            return
        self.b = T(3)
        use(self.a)
        print("late")

    def show(self):
        print("show", self.a.n, self.b.n)


def main():
    var s = S(1)
    print("m")
    s.show()
    print("e")
