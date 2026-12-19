@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def bad() raises -> Int:
    print("raise")
    raise Error("e")


def use(w: W):
    print("use", w.n)


def main():
    try:
        var q: W
        var b: W
        var m: W
        b = W(2)
        q = W(1)
        m = W(3)
        _ = bad()
        use(q)
        use(b)
        use(m)
    except:
        print("handler")
    print("end")
