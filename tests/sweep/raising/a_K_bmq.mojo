@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def use(w: W):
    print("use", w.n)


def main():
    var k = 0
    try:
        var q = W(1)
        var b = W(2)
        var m = W(3)
        if k == 0:
            print("raise")
            raise Error("k")
        use(b)
        use(m)
        use(q)
    except:
        print("handler")
    print("end")
