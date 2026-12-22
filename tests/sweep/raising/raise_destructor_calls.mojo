def never(n: Int) -> Bool:
    return n > 99


@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        if never(2):
            return
        print("del", self.n)


def bad() raises -> Int:
    raise Error("e")


def h(var x: W, k: Int):
    print("h", x.n, k)


def f(var p: W) raises:
    var a = W(5)
    h(W(3), bad())
    print(a.n, p.n)


def main():
    try:
        f(W(1))
    except:
        print("caught")
