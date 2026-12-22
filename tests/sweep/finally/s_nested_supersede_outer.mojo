@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def mk(n: Int) -> W:
    print("mk", n)
    return W(n)


def f() -> W:
    try:
        try:
            return mk(1)
        finally:
            print("inner")
    finally:
        print("outer")
        return mk(2)


def main():
    var g = f()
    print("got", g.n)
    print("end")
