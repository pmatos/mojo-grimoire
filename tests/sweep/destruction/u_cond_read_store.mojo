@fieldwise_init
struct W(Copyable):
    var n: Int

    def __deinit__(deinit self):
        print("del W", self.n)


@fieldwise_init
struct D(Movable):
    var w: W

    def __deinit__(deinit self):
        print("del D")


def f(n: Int):
    var d = D(W(1))
    if d.w.n == n:
        d.w = W(2)
    print("mid")
    d = D(W(3))
    print(d.w.n)


def main():
    f(1)
    f(4)
