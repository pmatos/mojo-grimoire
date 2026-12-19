@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def bad() raises -> Int:
    print("raise")
    raise Error("e")


def deeper() raises:
    print("deeper")
    _ = bad()


def use(w: W):
    print("use", w.n)


def main():
    try:
        var q = W(1)
        var b = W(2)
        var m = W(3)
        deeper()
        use(b)
        use(q)
        use(m)
    except:
        print("handler")
    print("end")
