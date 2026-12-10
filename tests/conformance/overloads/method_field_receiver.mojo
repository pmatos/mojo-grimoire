struct S(Copyable, Movable):
    var v: Int

    def __init__(out self):
        self.v = 1

    def m(self) -> Int:
        return self.v

    def m(mut self, k: Int) -> Int:
        self.v = k
        return 0


struct T:
    var s: S

    def __init__(out self):
        self.s = S()


def main():
    var t = T()
    print(t.s.m(), t.s.m(6), t.s.m())
