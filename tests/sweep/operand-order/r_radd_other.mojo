struct V(Movable):
    var a: Int

    def __init__(out self, a: Int):
        self.a = a

    def __radd__(self, var b: Int) -> Int:
        return b + self.a


struct MV(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, mut xs: List[Int]) -> V:
        xs.append(1)
        print("vget", len(xs))
        return V(5)

    def __setitem__(mut self, mut xs: List[Int], v: V):
        self.a = v.a


def main():
    var mv = MV()
    var xs: List[Int] = [3]
    var ys: List[Int] = [7]
    print(xs[0] + mv[ys])
    print(len(xs))
