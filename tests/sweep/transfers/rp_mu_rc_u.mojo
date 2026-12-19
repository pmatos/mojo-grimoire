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


def fm(mut a: T):
    print("in", a.n)
    a.n += 100


def main():
    var x = T(1)
    print("go")
    fm(idr(x))
    print("after")
    print("then", x.n)
    print("end")
