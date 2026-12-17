@fieldwise_init
struct C(ImplicitlyCopyable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


struct Q(Movable):
    var v: Int

    def __init__(out self):
        self.v = 5

    def __getitem__(ref self, i: Int) -> ref [self] Int:
        return self.v

    def __setitem__(mut self, i: Int, v: Int):
        self.v = v

    def __deinit__(deinit self):
        print("del Q")


def f(x: Int, y: Int):
    print("f", x, y)


def main():
    var a = C(1)
    var q = Q()
    f(a.n, q[0])
