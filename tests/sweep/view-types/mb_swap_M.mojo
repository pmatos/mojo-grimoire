struct M(Movable):
    var n: Int

    def __init__(out self, n: Int):
        print("new", n)
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


def main() raises:
    var xs = List[M]()
    xs.append(M(1))
    xs.append(M(2))
    xs[0:].swap_elements(0, 1)
    print(xs[0].n)
