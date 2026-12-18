struct M(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, mut xs: List[Int]) -> Int:
        xs.append(1)
        print("get", len(xs))
        return 0

    def __setitem__(mut self, mut xs: List[Int], v: Int):
        self.a = v


def two(a: Int, b: Int):
    print(a, b)


def lst(a: Int, b: List[Int]):
    print(a, b)


struct Q(Movable):
    def __init__(out self):
        pass

    def m(self, a: Int, b: Int):
        print(a, b)


def main():
    var m = M()
    var q = Q()
    var xs: List[Int] = [3]
    for i in range(m[xs], xs[0]):
        print(i)
    print(len(xs))
