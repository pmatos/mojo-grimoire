struct M(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n


def main():
    var xs = List[M]()
    xs.append(M(1))
    xs[::1] = xs
