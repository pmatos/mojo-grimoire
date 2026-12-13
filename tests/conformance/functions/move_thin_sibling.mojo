def one() -> Int:
    return 1


struct A(Movable):
    var xs: List[A]
    var op: def() thin -> Int

    def __init__(out self):
        self.xs = List[A]()
        self.op = one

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
