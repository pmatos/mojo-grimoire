@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def use(w: W):
    print("use", w.n)


struct S:
    var w: W
    var v: W
    var k: Int

    def __init__(out self, k: Int):
        self.w = W(1)
        self.v = W(2)
        self.k = k

    def into(self, deinit o: S) -> Int:
        try:
            return self.k
        finally:
            print("fin")
            use(o.v)


def main():
    var s = S(3)
    var t = S(4)
    print("got", s.into(t^))
    print("end")
