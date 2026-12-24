@fieldwise_init
struct P(Movable):
    var a: Int
    var b: String

    def __deinit__(deinit self):
        print("del P", self.a)


@fieldwise_init
struct Q(Movable):
    var p: P
    var r: P


def f(n: Int):
    var q = Q(P(1, String(1)), P(2, String(2)))
    print("a")
    if n > 0:
        q.p.b = String(9)
        q = Q(P(3, String(3)), P(4, String(4)))
    else:
        q.p = P(5, String(5))
    print(q.p.a)


def main():
    f(1)
    print("--")
    f(0)
