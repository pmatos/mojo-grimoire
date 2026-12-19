struct T(ImplicitlyCopyable, RegisterPassable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


@fieldwise_init
struct P(Movable):
    var t: T


def idr(ref a: T) -> ref[a] T:
    return a


def main():
    var x = T(1)
    print("go")
    var ys: List[T] = [idr(x)]
    print("in", ys[0].n)
    print("after")
    print("then", x.n)
    print("end")
