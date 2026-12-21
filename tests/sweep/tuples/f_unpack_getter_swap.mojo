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


def main():
    var r = R(10)
    var a = 0
    a, r[0] = (r[3], a)
    print(a, r.n)
