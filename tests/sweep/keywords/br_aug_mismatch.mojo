struct S:
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __getitem__(self, i: Int) -> Int:
        return i

    def __setitem__(mut self, j: Int, v: Int):
        print("set", j, v)


def main():
    var s = S(1)
    s[i=1] += 3
