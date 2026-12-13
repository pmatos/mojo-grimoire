struct A(Movable):
    var xs: List[A]

    def __init__(out self):
        self.xs = List[A]()

    def __deinit__(deinit self):
        pass


def main():
    var a = A()
    a.xs.append(A())
    a = a.xs[0]^
    print(1)
