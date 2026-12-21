struct R(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __getitem__(self, i: Int) -> Int:
        print("get", i)
        return self.n + i

    def __setitem__(mut self, i: Int, v: Int):
        print("set", i, v)
        self.n = v


def num(n: Int) -> Int:
    print("num", n)
    return n


def main():
    var r = R(1)
    r[num(1)], r[num(2)] = (num(3), num(4))
    print(r.n)
