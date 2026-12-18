def bump(mut k: Int) -> Int:
    k += 1
    print("bump", k)
    return k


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


def idr(ref x: Int) -> ref[x] Int:
    return x


struct S(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, i: Int) -> Int:
        print("sget", i)
        return self.a

    def __setitem__(mut self, i: Int, v: Int):
        print("sset", i, v)
        self.a = v


def main():
    var k = 1
    var r = R()
    var s = S()
    s[bump(k)] += bump(k)
    print(s.a)
    print("k", k)
