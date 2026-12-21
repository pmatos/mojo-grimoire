struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


@fieldwise_init
struct P(Movable):
    var t: T

def bump(xs: List[T]):
    for ref e in xs:
        e.n += 100


def main():
    var xs: List[T] = [T(1), T(2)]
    bump(xs)
    print("then", xs[0].n)
