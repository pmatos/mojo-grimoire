@fieldwise_init
struct H(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def main():
    var h = H(1)
    var g = H(2)
    var t = True
    print(t and h.n < g.n)
