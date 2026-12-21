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
    var x = M(1)
    print("s")
    var t = Tuple[M, Int](x^, 2)
    print("e", t[0].n)
