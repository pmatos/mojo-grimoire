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
    a.xs[n[[1, 2]][True]] = a^
    print(1)
