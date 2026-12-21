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


def rd(t: T) -> Int:
    print("rd", t.n)
    return t.n


def main():
    var x = T(1)
    var t = (x^, rd(x))
    print("e", t[0].n, t[1])
