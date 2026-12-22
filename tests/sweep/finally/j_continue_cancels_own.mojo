@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def mk(n: Int) -> W:
    print("mk", n)
    return W(n)


def f() -> W:
    for i in range(3):
        try:
            return mk(i)
        finally:
            print("fin", i)
            continue
    return W(9)


def main():
    var g = f()
    print("got", g.n)
    print("end")
