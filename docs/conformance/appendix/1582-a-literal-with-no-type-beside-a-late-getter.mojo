struct M(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, mut xs: List[Int]) -> Int:
        xs.append(1)
        return 0

    def __setitem__(mut self, mut xs: List[Int], v: Int):
        self.a = v


def main():
    var m = M()         # M declares __getitem__ and __setitem__
    var xs: List[Int] = [3]
    var w = [m[xs], xs[0]]   # the getter appends to its mut argument
    print(w)
