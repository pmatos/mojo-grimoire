struct T(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(ref self, i: Int) -> ref[self] Int:
        print("tget", i)
        return self.a

    def __setitem__(mut self, i: Int, v: Int):
        print("tset", i, v)
        self.a = v


struct Z(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, k: Int) -> Int:
        print("zget", k)
        return 0

    def __setitem__(mut self, k: Int, v: Int):
        self.a = v


def bump(mut k: Int) -> Int:
    k += 1
    print("bump", k)
    return k


def main():
    var k = 0
    var t = T()
    var z = Z()
    t[z[k]] += bump(k)
    print(t.a, k)
    t[z[bump(k)]] += bump(k)
    print(t.a, k)
    t[0] += t[0]
    print(t.a)
