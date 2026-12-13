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
    var b = A()
    a.xs[h()] = b^
    print(len(a.xs))
    print(1)
