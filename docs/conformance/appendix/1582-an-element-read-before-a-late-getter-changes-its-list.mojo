struct M(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, mut xs: List[Int]) -> Int:
        xs.append(1)
        return 0

    def __setitem__(mut self, mut xs: List[Int], v: Int):
        self.a = v


def rf3(var a: Int, ref b: Int):
    print(a, b)


def main():
    var m = M()         # M declares __getitem__ and __setitem__
    var xs: List[Int] = [3]
    rf3(xs[0], m[xs])   # the getter appends to its mut argument
