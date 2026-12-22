@fieldwise_init
struct W(Movable):
    var n: Int
    var k: Int

    def __deinit__(deinit self):
        print("del", self.n, self.k)


def f(var v: W, n: Int) raises:
    try:
        if n > 1:
            var w = v^
            print("moved", w.n)
            raise Error("e")
    finally:
        print("finally")
    print("end", v.n)


def main():
    for i in range(1, 3):
        try:
            f(W(i, 5), i)
        except e:
            print(e)
