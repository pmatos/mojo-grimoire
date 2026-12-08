@fieldwise_init
struct G(Movable):
    var n: Int

    def __getitem__(self, i: Int) -> Int:
        print("get", self.n, i)
        return self.n

    def __setitem__(mut self, i: Int, v: Int):
        self.n = v


def main():
    var g = G(1)
    var h = G(2)
    print([g[0]], h[0])
    print(g[1], [g[0]])
    print([g[0]], g[1])
