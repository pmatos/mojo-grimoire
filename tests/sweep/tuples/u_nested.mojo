struct M(Movable):
    var n: Int

    def __init__(out self, n: Int):
        print("new", n)
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)

    def bump(mut self):
        self.n += 10


def main():
    print("s")
    var a, (b, c) = (M(1), (M(2), M(3)))
    print("e", a.n, b.n, c.n)
