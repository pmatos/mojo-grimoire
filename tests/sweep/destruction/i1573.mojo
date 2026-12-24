@fieldwise_init
struct W(Copyable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


@fieldwise_init
struct D(Movable):
    var w: W
    var k: Int


def f(c: Bool):
    var d = D(W(0), 2)
    var k = 1
    if c:
        k[0] += d.w.n
    else:
        d.w = W(3)
    print(k[0])
    print("end")


def main():
    f(True)
