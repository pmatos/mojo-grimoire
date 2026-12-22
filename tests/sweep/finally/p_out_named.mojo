@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def use(w: W):
    print("use", w.n)


def f(out r: W):
    var o = W(3)
    try:
        r = W(1)
        return
    finally:
        print("fin")
        use(o)


def main():
    var g = f()
    print("got", g.n)
    print("end")
