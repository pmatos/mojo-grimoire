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


struct S(Movable):
    var a: Int

    def __init__(out self):
        self.a = 5

    def __getitem__(self, i: Int) -> Int:
        print("sget", i)
        return self.a

    def __setitem__(mut self, i: Int, v: Int):
        print("sset", i, v)
        self.a = v


def bump(mut k: Int) -> Int:
    k += 1
    print("bump", k)
    return k


def main():
    var k = 0
    var t = T()
    var s = S()
    t[0] += s[1]
    print(t.a)
    t[k] += s[bump(k)]
    print(t.a, k)
    t[s[2]] += s[3]
    print(t.a)
