@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def mk(n: Int) -> W:
    print("mk", n)
    return W(n)


def f(k: Int) -> W:
    for i in range(3):
        try:
            return mk(i)
        finally:
            print("fin", i)
            if i == k:
                break
    return W(9)


def main():
    var g = f(0)
    print("got", g.n)
    var h = f(5)
    print("got", h.n)
    print("end")
