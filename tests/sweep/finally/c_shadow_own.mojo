@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def use(w: W):
    print("use", w.n)


def f() -> W:
    var x = W(1)
    try:
        var x = W(2)
        print("in", x.n)
        return x^
    finally:
        use(x)


def main():
    var g = f()
    print("got", g.n)
    print("end")
