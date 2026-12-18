struct S(Movable):
    var a: Int

    def __init__(out self):
        self.a = 5

    def __getitem__(self, i: Int) -> ref [self] Int:
        print("sget", i)
        return self.a

    def __setitem__(mut self, i: Int, v: Int):
        print("sset", i, v)
        self.a = v


def main():
    var s = S()
    s[0] += 1
    print(s.a)
    s[0] = 9
    print(s.a)
