struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


@fieldwise_init
struct P(Movable):
    var t: T


def at(ref a: Int) -> ref[a] Int:
    return a


def main():
    var n = 1
    print("go")
    at(n) += 7
    print("after")
    print("then", n)
    print("end")
