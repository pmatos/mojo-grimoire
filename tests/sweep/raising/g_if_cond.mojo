@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def use(w: W):
    print("use", w.n)


def check(w: W) raises -> Bool:
    print("check", w.n)
    raise Error("c")


def main():
    try:
        var a = W(1)
        var b = W(2)
        if check(a):
            use(b)
        use(a)
    except:
        print("handler")
    print("end")
