@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def use(w: W):
    print("use", w.n)


def g_r(w: W) raises:
    print("raise", w.n)
    raise Error("g")


def f(var p: W) raises:
    var a = W(5)
    var b = W(6)
    g_r(p)
    use(b)
    use(a)


def main():
    try:
        f(W(1))
    except:
        print("caught")
    print("end")
