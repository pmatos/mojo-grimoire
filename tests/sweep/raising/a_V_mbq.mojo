@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def bad_void() raises:
    print("raise")
    raise Error("v")


def use(w: W):
    print("use", w.n)


def main():
    try:
        var q = W(1)
        var b = W(2)
        var m = W(3)
        bad_void()
        use(m)
        use(b)
        use(q)
    except:
        print("handler")
    print("end")
