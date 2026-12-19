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


def f(var a: T, var ws: List[T]):
    ref e = idt(a)
    print("f")
    ws[0] = T(9)
    print("f2")
    use(e)
    print("f3")


def main():
    f(T(1), [T(3), T(4)])
    print("e")
