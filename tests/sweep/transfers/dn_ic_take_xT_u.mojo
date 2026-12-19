struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)

    def take(self, deinit o: Self):
        print("take", self.n, o.n)

    def done(deinit self):
        print("done", self.n)

    def own(var self) -> Int:
        print("own", self.n)
        return self.n


@fieldwise_init
struct P(Movable):
    var t: T


def main():
    var w = T(4)
    var x = T(1)
    print("go")
    w.take(x^)
    print("after")
    print("then", x.n)
    print("end")
