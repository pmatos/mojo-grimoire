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
        _ = bad_on(b)
        use(m)
        use(q)
    except:
        print("handler")
    print("end")
