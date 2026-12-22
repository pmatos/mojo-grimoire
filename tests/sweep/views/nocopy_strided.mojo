struct M(Movable):
    var n: Int

    def __init__(out self, n: Int):
        print("new", n)
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


def main():
    var xs = List[M]()
    xs.append(M(1))
    var a = xs[::1]
