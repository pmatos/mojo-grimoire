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


struct MR(Movable):
    var a: Int

    def __init__(out self):
        self.a = 0

    def __getitem__(self, ref l: List[Int]) -> Int:
        print("mrget", len(l))
        return self.a

    def __setitem__(mut self, ref l: List[Int], v: Int):
        print("mrset", len(l), v)
        self.a = v


def inca(mut a: Int, b: Int):
    a += 1
    print(a, b)


def main():
    var m = M()         # M and MR declare __getitem__ and __setitem__
    var mr = MR()       # MR's take their list ref
    var ys: List[Int] = [4, 6]
    mr[[m[ys]]] += ys[0]
    print(mr.a)
