@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def use(w: W):
    print("use", w.n)


struct P(Movable):
    var a: W
    var b: W
    var c: W

    def __init__(out self, k: Int) raises:
        self.b = W(2)
        self.c = W(3)
        if k == 1:
            print("raise")
            raise Error("init")
        self.a = W(1)

    def __deinit__(deinit self):
        print("delP")


def main():
    try:
        var p = P(1)
        use(p.a)
    except:
        print("handler")
    print("end")
