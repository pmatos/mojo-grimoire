def e(n: Int) -> Int:
    print("e", n)
    return n


struct S:
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __getitem__(self, i: Int, j: Int) -> Int:
        print("get", i, j)
        return i * 10 + j

    def __setitem__(mut self, i: Int, j: Int, v: Int):
        print("set", i, j, v)


def main():
    var s = S(1)
    s.__setitem__(v=e(1), j=e(2), i=e(3))
    S.__setitem__(s, j=e(4), v=e(5), i=e(6))
    print(s.__getitem__(j=e(7), i=e(8)), e(9))
    print(S.__getitem__(s, j=e(7), i=e(8)), e(9))
    print(s.n)
