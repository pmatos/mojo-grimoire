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
    var p0 = P(T(1))
    print("go")
    _ = p0.t.own()
    print("after")
    print("then", p0.t.n)
    print("end")
