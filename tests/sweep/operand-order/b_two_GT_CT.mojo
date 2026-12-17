struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


def peek(t: T) -> Int:
    print("peek", t.n)
    return t.n


@fieldwise_init
struct W(Movable):
    var v: Int

    def __getitem__(self, i: Int) -> Int:
        print("get", i)
        return self.v

    def __setitem__(mut self, i: Int, x: Int):
        self.v = x


def f(a: Int, b: Int):
    print("call")


def main():
    var t1 = T(1)
    var t2 = T(2)
    var w = W(7)
    f(w[t1.n], peek(t2))
    print("end")
