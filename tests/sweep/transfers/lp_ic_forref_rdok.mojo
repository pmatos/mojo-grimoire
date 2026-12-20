struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


@fieldwise_init
struct P(Movable):
    var t: T

def show(xs: List[T]):
    for ref e in xs:
        print("e", e.n)


def main():
    var xs: List[T] = [T(1), T(2)]
    print("go")
    show(xs)
    print("end")
