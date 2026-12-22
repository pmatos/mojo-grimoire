@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def use(w: W):
    print("use", w.n)


def f() -> W:
    var a = W(1)
    try:
        return a
    finally:
        use(a)


def main():
    var g = f()
    print("got", g.n)
    print("end")
