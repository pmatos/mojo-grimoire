@fieldwise_init
struct G(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def show(a: Array[Int, 3]):
    print(a[0], a[1], a[2])


def main():
    var g = G(1)
    var k = G(3)
    show([g.n, k.n, g.n])
    print("after")
