struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)

    def addto(mut self, o: T):
        self.n += o.n
        print("in", self.n, o.n)


@fieldwise_init
struct P(Movable):
    var t: T


@fieldwise_init
struct Q(Movable):
    var t: T
    var u: T


def main():
    var q = Q(T(1), T(2))
    print("go")
    q.t.addto(q.u)
    print("then", q.t.n, q.u.n)
    print("end")
