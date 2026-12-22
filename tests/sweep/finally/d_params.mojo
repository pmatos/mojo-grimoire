@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def use(w: W):
    print("use", w.n)


def f(var a: W, var b: W, c: W) -> Int:
    var l = W(4)
    try:
        print("try")
        return 7
    finally:
        print("fin")
        use(a)
        use(c)


def main():
    var c = W(3)
    print("got", f(W(1), W(2), c))
    print("end")
