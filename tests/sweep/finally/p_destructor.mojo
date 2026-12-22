@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def use(w: W):
    print("use", w.n)


struct S:
    var w: W
    var k: Int

    def __init__(out self, k: Int):
        self.w = W(1)
        self.k = k

    def __deinit__(deinit self):
        try:
            if self.k == 1:
                return
            print("on")
        finally:
            print("fin")
            use(self.w)


def main():
    var s = S(1)
    print(s.k)
    var t = S(2)
    print(t.k)
    print("end")
