struct M(Movable):
    var n: Int

    def __init__(out self):
        self.n = 1

    def __getitem__(self, mut xs: List[Int]) -> Int:
        xs.append(4)
        return self.n

    def __setitem__(mut self, mut xs: List[Int], v: Int):
        self.n = v


def two(a: Int, b: Int):
    print(a, b)


def main():
    var m = M()         # M declares __getitem__ and __setitem__
    var xs: List[Int] = [1, 2, 3]
    two(m[xs], xs[0])   # the getter appends to its mut argument
