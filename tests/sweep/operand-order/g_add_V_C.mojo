struct R(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, mut k: Int) -> Int:
        k += 1
        print("get", k)
        return k

    def __setitem__(mut self, mut k: Int, v: Int):
        self.a = v


@fieldwise_init
struct V(Copyable, Movable):
    var n: Int

    def __iadd__(mut self, o: Int):
        print("iadd", self.n, o)
        self.n += o


struct S(Movable):
    var a: V

    def __init__(out self):
        self.a = V(0)

    def __getitem__(self, i: Int) -> V:
        print("sget", i)
        return self.a.copy()

    def __setitem__(mut self, i: Int, v: V):
        print("sset", i, v.n)
        self.a = v.copy()


def bump(mut k: Int) -> Int:
    k += 1
    print("bump", k)
    return k


def main():
    var k = 1
    var r = R()
    var s = S()
    s[r[k]] += bump(k)
    print(s.a.n)
    print("k", k)
