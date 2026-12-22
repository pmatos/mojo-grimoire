struct R(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("rdel", self.n)

    def __getitem__(self, i: Int) -> Int:
        print("getitem", i)
        return self.n + i

    def __setitem__(mut self, i: Int, v: Int):
        print("setitem", i, v)
        self.n = v


def mr(n: Int) -> R:
    print("mr", n)
    return R(n)


def num(n: Int) -> Int:
    print("num", n)
    return n


def main():
    var r = mr(5)
    print("go")
    r[num(1)] += num(2)
    print("after")
