@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


struct E(Movable):
    var n: Int

    def __init__(out self, n: Int) raises:
        print("raise", n)
        raise Error("i")


def use(w: W):
    print("use", w.n)


def main():
    try:
        var q = W(1)
        var b = W(2)
        var m = W(3)
        _ = E(5)
        use(q)
        use(m)
        use(b)
    except:
        print("handler")
    print("end")
