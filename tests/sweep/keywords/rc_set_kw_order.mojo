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
    s[j=e(1), i=e(2)] = e(3)
    s[j=e(1), i=e(2)] += e(3)
    print(s[j=e(4), i=e(5)])
