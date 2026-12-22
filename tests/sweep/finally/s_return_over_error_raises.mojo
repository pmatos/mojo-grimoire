@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def bad() raises -> Int:
    print("raise")
    raise Error("e")


def mk(n: Int) -> W:
    print("mk", n)
    return W(n)


def f() raises -> W:
    try:
        _ = bad()
    finally:
        print("fin")
        return mk(2)


def main() raises:
    var g = f()
    print("got", g.n)
    print("end")
