struct S(Movable):
    var a: Int

    def __init__(out self):
        self.a = 5

    def __getitem__(ref self, i: Int) -> ref [self] Int:
        print("sget", i)
        return self.a

    def __setitem__(mut self, i: Int, v: Int):
        print("sset", i, v)
        self.a = v


def f(s: S):
    s[0] += 1


def main():
    var s = S()
    f(s)
    print(s.a)
