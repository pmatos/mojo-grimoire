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
        return mk(1)
    finally:
        try:
            print("inner")
            _ = bad()
        finally:
            print("inner fin")


def main():
    try:
        var g = f()
        print("got", g.n)
    except:
        print("caught")
    print("end")
