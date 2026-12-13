struct A(Movable):
    var xs: List[A]

    def __init__(out self):
        self.xs = List[A]()

    def __deinit__(deinit self):
        pass


def main():
    var a = A()
    a.xs.append(A())
    var v: Array[Int, 1] = [1]
    print(v[1])
    a.xs[0] = a^
    print(1)
