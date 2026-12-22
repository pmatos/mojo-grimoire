@fieldwise_init
struct W(Movable):
    var n: Int
    var k: Int

    def __deinit__(deinit self):
        print("del", self.n)


def check(n: Int) raises:
    if n > 1:
        raise Error("e")


def f(n: Int):
    var v = W(n, 5)
    try:
        check(v.n)
        v = W(3, 4)
    except:
        print("caught")
    print(v.k)


def main():
    f(1)
    f(2)
