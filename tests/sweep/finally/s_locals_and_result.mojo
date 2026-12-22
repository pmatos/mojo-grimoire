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


def f() raises -> W:
    var o = W(8)
    try:
        return mk(1)
    finally:
        var p = W(5)
        var q = W(6)
        print("fin")
        _ = bad()
        use(o)
        use(q)
        use(p)


def main():
    try:
        var g = f()
        print("got", g.n)
    except:
        print("caught")
    print("end")
