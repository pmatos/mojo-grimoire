struct A(Movable):
    var xs: List[A]

    def __init__(out self):
        self.xs = List[A]()

    def __deinit__(deinit self):
        pass


def f(a: A):
    a.xs[0] = a^


def main():
    f(A())
