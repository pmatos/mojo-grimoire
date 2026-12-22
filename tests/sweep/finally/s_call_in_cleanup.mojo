@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def use(w: W):
    print("use", w.n)


def mk(n: Int) -> W:
    print("mk", n)
    return W(n)


def g() -> W:
    try:
        return mk(5)
    finally:
        print("g fin")


def f() -> W:
    try:
        return mk(1)
    finally:
        print("fin")
        var x = g()
        use(x)


def main():
    var r = f()
    print("got", r.n)
    print("end")
