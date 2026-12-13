struct A(Movable):
    var xs: List[A]

    def __init__(out self):
        self.xs = List[A]()

    def __deinit__(deinit self):
        pass


@fieldwise_init
struct C(Movable):
    var a: A
    var b: A


def main():
    var c = C(A(), A())
    c.a.xs.append(A())
    c.a.xs[0] = c.b^
    c.b = A()
    print(1)
