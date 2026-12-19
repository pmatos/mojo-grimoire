@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


@fieldwise_init
struct G(Movable):
    var n: Int

    def __getitem__(self, i: Int) raises -> Int:
        print("raise", i)
        raise Error("g")

    def __setitem__(mut self, i: Int, v: Int):
        print("set", i, v)


def use(w: W):
    print("use", w.n)


def main():
    var g = G(0)
    try:
        var q = W(1)
        var b = W(2)
        var m = W(3)
        _ = g[0]
        use(b)
        use(m)
        use(q)
    except:
        print("handler")
    print("end")
