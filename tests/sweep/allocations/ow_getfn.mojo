from std.memory import OwnedPointer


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


def rd(t: T):
    print("rd", t.n)


def mu(mut t: T):
    t.n += 1
    print("mu", t.n)


def va(var t: T):
    print("va", t.n)


def main():
    var o = OwnedPointer(T(1))
    rd(o[])
    mu(o[])
    va(o[])
    print("end")
