@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def check(n: Int) raises:
    if n > 1:
        raise Error("e")


def set(mut w: W, n: Int) raises:
    check(n)
    w = W(n)


def main():
    var w = W(0)
    try:
        set(w, 1)
        print("set", w.n)
        set(w, 2)
    except e:
        print("kept", w.n, e)
