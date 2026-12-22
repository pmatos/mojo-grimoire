@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def use(w: W):
    print("use", w.n)


def f(ref a: W) -> ref [a] W:
    try:
        return a
    finally:
        print("fin")
        use(a)


def main():
    var a = W(1)
    ref g = f(a)
    print("got", g.n)
    print("end")
