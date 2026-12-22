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


def f() -> W:
    try:
        return mk(1)
    finally:
        try:
            _ = bad()
        except:
            print("handler")


def main():
    var g = f()
    print("got", g.n)
    print("end")
