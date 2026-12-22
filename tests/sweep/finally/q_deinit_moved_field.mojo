@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


struct S:
    var w: W
    var v: W
    var k: Int

    def __init__(out self, k: Int):
        self.w = W(1)
        self.v = W(2)
        self.k = k

    def into(deinit self) -> W:
        try:
            return self.w^
        finally:
            print("fin")
            self.w = W(7)


def main():
    var s = S(3)
    var g = s^.into()
    print("got", g.n)
    print("end")
