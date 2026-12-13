struct A(Movable):
    var xs: List[A]

    def __init__(out self):
        self.xs = List[A]()

    def __deinit__(deinit self):
        pass


def main():
    var a = A()
    a.xs.append(A())
    a.xs[0].xs.append(A())
    a.xs[0].xs[0] = a^
    print(1)
