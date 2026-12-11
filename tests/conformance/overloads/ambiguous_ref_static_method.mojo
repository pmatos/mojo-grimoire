struct S(Copyable, Movable):
    var v: Int

    def __init__(out self, v: Int):
        self.v = v

    def m(ref self, k: List[Int]) -> ref [self] Int:
        return self.v

    def m(ref self, k: Array[Int, 2]) -> ref [self] Int:
        return self.v


def main():
    var s = S(1)
    ref r = S.m(s, [1, 2])
    print(r)
