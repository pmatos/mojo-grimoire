struct SL(Movable):
    var l: List[Int]

    def __init__(out self):
        self.l = [0]

    def __getitem__(self, i: Int) -> List[Int]:
        return self.l.copy()

    def __setitem__(mut self, i: Int, v: List[Int]):
        print("slset", v)
        self.l = v.copy()


struct M(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, mut xs: List[Int]) -> Int:
        xs.append(1)
        return 0

    def __setitem__(mut self, mut xs: List[Int], v: Int):
        self.a = v


def two(a: Int, b: Int):
    print(a, b)


def main():
    var m = M()         # M and SL declare __getitem__ and __setitem__
    var sl = SL()
    two(m[sl[0]], 7)    # m's getter takes sl[0] mut
    print(sl.l)
