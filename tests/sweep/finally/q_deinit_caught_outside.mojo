@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def use(w: W):
    print("use", w.n)


def bad() raises -> Int:
    print("raise")
    raise Error("e")


struct S:
    var w: W
    var v: W
    var k: Int

    def __init__(out self, k: Int):
        self.w = W(1)
        self.v = W(2)
        self.k = k

    def into(deinit self) -> Int:
        try:
            try:
                _ = bad()
            finally:
                print("fin")
                use(self.v)
        except:
            print("handler")
        return 4


def main():
    var s = S(3)
    print("got", s^.into())
    print("end")
