struct Z(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, mut k: Int) -> Int:
        k += 1
        print("zget", k)
        return 0

    def __setitem__(mut self, mut k: Int, v: Int):
        self.a = v


struct Q(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(ref self, i: Int) -> ref [self] Int:
        print("qget", i)
        return self.a

    def __setitem__(mut self, i: Int, v: Int):
        print("qset", i, v)
        self.a = v


struct S(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, i: Int) -> Int:
        return self.a

    def __setitem__(mut self, i: Int, v: Int):
        print("sset", i, v)
        self.a = v


def main():
    var n = 7
    var z = Z()
    var q = Q()
    n[z[q.a]] = q[0]
    print(n, q.a)
    var s = S()
    s[z[q.a]] = q[0]
    print(s.a, q.a)
    print(q[0] + z[q.a])
