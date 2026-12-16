# A subscript that is the index of another getter, passed by reference, is
# called in its turn, before the later argument is located.
struct Grow(Movable):
    var n: Int

    def __init__(out self):
        self.n = 0

    def __getitem__(self, mut xs: List[Int]) -> Int:
        xs.append(7)
        return 1

    def __setitem__(mut self, mut xs: List[Int], v: Int):
        self.n = v


struct ByRef(Movable):
    var n: Int

    def __init__(out self):
        self.n = 0

    def __getitem__(self, ref i: Int) -> Int:
        print("get", i)
        return i

    def __setitem__(mut self, ref i: Int, v: Int):
        self.n = v


def main():
    var g = Grow()
    var h = ByRef()
    var xs: List[Int] = [1, 2, 3]
    var ys: List[Int] = [4, 5]
    xs.insert(h[g[ys]], ys[0])
    print(xs, ys)
    xs.resize(h[ys[0]], [xs[0]])
    print(xs)
