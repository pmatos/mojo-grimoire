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


struct W(Movable):
    var a: C
    var q: Q

    def __init__(out self):
        self.a = C(1)
        self.q = Q()

    def go(deinit self):
        print(self.a.n + self.q[0])


def main():
    var w = W()
    w^.go()
