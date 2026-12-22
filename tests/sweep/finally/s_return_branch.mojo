@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def mk(n: Int) -> W:
    print("mk", n)
    return W(n)


def f(k: Int) -> W:
    try:
        return mk(1)
    finally:
        print("fin")
        if k == 1:
            return mk(2)


def main():
    var g = f(0)
    print("got", g.n)
    var h = f(1)
    print("got", h.n)
    print("end")
