# The getter of a subscript read late is called once every argument of a
# list method is located, so it invalidates an element that a later argument
# reads, also inside a one-element literal.
struct Grow(Movable):
    var n: Int

    def __init__(out self):
        self.n = 0

    def __getitem__(self, mut xs: List[Int]) -> Int:
        xs.append(7)
        return 1

    def __setitem__(mut self, mut xs: List[Int], v: Int):
        self.n = v


def main():
    var g = Grow()
    var xs: List[Int] = [1, 2, 3]
    xs.resize(g[xs], [xs[0]])
    print(xs)
