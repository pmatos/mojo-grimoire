@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def use(w: W):
    print("use", w.n)


def bad() raises -> Int:
    print("raise")
    raise Error("e")


def mk(n: Int) -> W:
    print("mk", n)
    return W(n)


def f(var o: W) raises -> W:
    try:
        return mk(1)
    finally:
        print("fin")
        _ = bad()
        use(o)


def main():
    try:
        var g = f(W(8))
        print("got", g.n)
    except:
        print("caught")
    print("end")
