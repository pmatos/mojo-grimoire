@fieldwise_init
struct W(Movable):
    var n: Int
    var k: Int

    def __deinit__(deinit self):
        print("del", self.n, self.k)


@fieldwise_init
struct P(Movable):
    var w: W


def main() raises:
    var p = P(W(1, 2))
    try:
        print(p.w.n)
    finally:
        p.w = W(3, 4)
    print(p.w.n)
