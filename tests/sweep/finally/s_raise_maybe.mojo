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


def f(k: Int) raises -> W:
    var o = W(8)
    try:
        return mk(1)
    finally:
        print("fin")
        if k == 1:
            _ = bad()
        use(o)


def main():
    for k in range(2):
        try:
            var g = f(k)
            print("got", g.n)
        except:
            print("caught")
    print("end")
