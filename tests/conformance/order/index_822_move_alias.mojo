struct A(Movable):
    var xs: List[A]

    def __init__(out self):
        self.xs = List[A]()

    def __deinit__(deinit self):
        pass


def main():
    var a = A()
    a.xs.append(A())
    var n: Int = 5
    ref r = a
    n[[1, 2]][0] *= 3
    r.xs[0] = a^
    print(1)
