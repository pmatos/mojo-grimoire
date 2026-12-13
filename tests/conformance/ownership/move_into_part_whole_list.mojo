struct A(Movable):
    var xs: List[A]

    def __init__(out self):
        self.xs = List[A]()

    def __deinit__(deinit self):
        pass


def main():
    var v = List[A]()
    v.append(A())
    v[0].xs = v^
    print(1)
