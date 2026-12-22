@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def use(w: W):
    print("use", w.n)


struct S:
    var w: W

    def __init__(out self):
        self.w = W(1)

    def get(ref self) -> ref [self] W:
        try:
            return self.w
        finally:
            print("fin")
            use(self.w)


def main():
    var s = S()
    ref g = s.get()
    print("got", g.n)
    print("end")
