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
    n[[1, 2]][0] += 1
    var b = A()
    a.xs[0] = b^
    print(1)
