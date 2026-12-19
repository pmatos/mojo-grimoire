@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def use(w: W):
    print("use", w.n)


def bad_on(w: W) raises -> Int:
    print("raise", w.n)
    raise Error("e")


def main():
    try:
        var k = W(9)
        var q = W(1)
        var b = W(2)
        var m = W(3)
        _ = bad_on(k)
        use(m)
        use(q)
        use(b)
        use(k)
    except:
        print("handler")
    print("end")
