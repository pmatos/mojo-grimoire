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


def flag(b: Bool) -> Bool:
    print("flag", b)
    return b


def main():
    var ws = [T(3), T(4)]
    var y = T(5)
    var z = T(6)
    print("s")
    ws[0] = y if flag(True) else z
    print("m")
    use(ws[0])
    print("e")
