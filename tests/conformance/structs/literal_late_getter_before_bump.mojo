struct G(Movable):
    var v: Int

    def __init__(out self, v: Int):
        self.v = v

    def __getitem__(self, i: Int) -> Int:
        print("get", self.v)
        return self.v + i

    def __setitem__(mut self, i: Int, v: Int):
        self.v = v

    def __del__(deinit self):
        print("del G", self.v)


def bump(mut x: Int) -> Int:
    x += 1
    print("bump", x)
    return x


def main():
    var g = G(5)
    var q: List[Int] = [1, g[1], bump(g.v)]
    print(q)
