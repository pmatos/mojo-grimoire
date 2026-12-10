@fieldwise_init
struct G(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)

    def get(self) -> Int:
        print("get", self.n)
        return self.n


def bump_g(mut g: G) -> Int:
    g.n += 1
    print("bump", g.n)
    return g.n


def show(a: Array[Int, 1], b: Int):
    print(a[0], b)


def main():
    var g = G(1)
    show([g.get()], bump_g(g))
    print("after")
