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
    var q = W(1)
    var b = W(2)
    try:
        var m = W(3)
        var k = W(4)
        _ = bad()
        use(k)
        use(m)
        use(q)
        use(b)
    except:
        print("handler")
    print("end")
