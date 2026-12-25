@fieldwise_init
struct P(Movable):
    var a: Int
    var b: Int

    def __deinit__(deinit self):
        print("del P", self.a)


@fieldwise_init
struct Q(Movable):
    var p: P
    var r: P


def f(n: Int):
    var q = Q(P(1, 1), P(2, 2))
    print("a")
    if n > 0:
        q.p.b = 9
        q = Q(P(3, 3), P(4, 4))
    else:
        q.p = P(5, 5)
    print(q.p.a)


def main():
    f(1)
    print("--")
    f(0)
