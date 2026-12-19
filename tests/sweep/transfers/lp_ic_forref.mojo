struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


@fieldwise_init
struct P(Movable):
    var t: T


def main():
    var xs: List[T] = [T(1), T(2)]
    print("go")
    for ref e in xs:
        e.n += 100
        print("e", e.n)
    print("after")
    print("then", xs[0].n)
    print("end")
