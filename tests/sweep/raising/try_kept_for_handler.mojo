@fieldwise_init
struct W(Movable):
    var n: Int
    var k: Int

    def __deinit__(deinit self):
        print("del", self.n, self.k)


def num(n: Int) raises -> Int:
    if n > 1:
        raise Error("e")
    return n


def f(n: Int):
    var v = W(n, 5)
    try:
        print("n", v.n)
        print("num", num(n))
        print("body")
    except:
        print("caught", v.k)
    print("end")


def main():
    f(1)
    f(2)
