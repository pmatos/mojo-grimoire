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


def mk(n: Int) -> T:
    print("mk", n)
    return T(n)


def idt(ref t: T) -> ref[t] T:
    print("idt", t.n)
    return t


def main():
    print("s")
    use(idt(mk(1)))
    print("e")
