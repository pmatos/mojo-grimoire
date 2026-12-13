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


def main():
    var a = A()
    a.xs.append(A())
    var b = A()
    a.xs[0] = b^
    print(len(a.xs))
    print(a.xs[0].op())
