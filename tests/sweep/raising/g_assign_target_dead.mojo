@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def use(w: W):
    print("use", w.n)


def mk_r() raises -> W:
    print("mk_r")
    raise Error("r")


def main():
    try:
        var x = W(1)
        use(x)
        x = mk_r()
        use(x)
    except:
        print("handler")
    print("end")
