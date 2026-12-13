struct A(Movable):
    var xs: List[A]

    def __init__(out self):
        self.xs = List[A]()

    def __deinit__(deinit self):
        pass


def put(mut xs: List[A], var a: A):
    xs.append(a^)


def main():
    var a = A()
    put(a.xs, a^)
    print(1)
