struct S:
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __getitem__(self, i: Int, j: Int) -> Int:
        return i

    def __setitem__(mut self, i: Int, j: Int, v: Int):
        print("set", i, j, v)


def main():
    var s = S(1)
    s[2, j=4] = 3
    s[j=4, 2] = 3
