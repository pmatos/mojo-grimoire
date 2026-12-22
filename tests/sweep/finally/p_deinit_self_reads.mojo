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

    def __init__(out self):
        self.w = W(1)
        self.v = W(2)

    def into(deinit self) -> W:
        try:
            return self.w^
        finally:
            print("fin")
            use(self.v)


def main():
    var s = S()
    var g = s^.into()
    print("got", g.n)
    print("end")
