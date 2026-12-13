def idx() -> Int:
    return 0


struct A(Movable):
    var xs: List[A]

    def __init__(out self):
        self.xs = List[A]()

    def __deinit__(deinit self):
        pass


def main():
    var h = idx
    var a = A()
    a.xs.append(A())
    a.xs[h(1)] = a^
    print(1)
