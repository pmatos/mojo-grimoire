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


def idt(ref t: T) -> ref[t] T:
    print("idt", t.n)
    return t


def main():
    var x = T(1)
    var z = T(2)
    print("s")
    ref y = idt(idt(x))
    print("m")
    use(y)
    print("m2")
    use(z)
    print("e")
