@fieldwise_init
struct A(ImplicitlyCopyable):
    var n: Int

    def __getitem__(self, i: Int) -> Int:
        print("get a", i)
        return self.n + i

    def __setitem__(mut self, i: Int, v: Int):
        print("set a", i, v)
        self.n = v


struct R2(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __getitem__(self, i: Int) -> A:
        print("get r", i)
        return A(self.n + i)

    def __setitem__(mut self, i: Int, v: A):
        print("set r", i, v.n)
        self.n = v.n


def num(n: Int) -> Int:
    print("num", n)
    return n


def inc(mut n: Int):
    n += 1


def main():
    var r = R2(5)
    print("go")
    inc(r[num(1)][num(2)])
    print("after")
