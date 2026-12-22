@fieldwise_init
struct W(Movable):
    var n: Int
    var k: Int

    def __deinit__(deinit self):
        print("del", self.n, self.k)


def f(var v: W, n: Int):
    try:
        print("body", n)
    except:
        print("caught")
    else:
        print("else")
        v = W(3, 4)
    print("end", v.n)


def main():
    f(W(1, 2), 5)
