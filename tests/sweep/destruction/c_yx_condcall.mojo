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


def pos(t: T) -> Bool:
    print("pos", t.n)
    return t.n > 0


def main():
    var y = T(2)
    var x = T(1)
    print("s")
    if pos(x) and pos(y):
        print("both")
    print("e")
