@fieldwise_init
struct W(Movable):
    var n: Int

    def fail(self) raises:
        print("raise", self.n)
        raise Error("m")

    def __add__(self, o: W) raises -> W:
        print("raise", self.n, o.n)
        raise Error("o")

    def __deinit__(deinit self):
        print("del", self.n)


def use(w: W):
    print("use", w.n)


def main():
    try:
        var q = W(1)
        var b = W(2)
        var m = W(3)
        _ = b + m
        use(b)
        use(m)
        use(q)
    except:
        print("handler")
    print("end")
