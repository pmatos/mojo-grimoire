@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


struct S(Movable):
    var w: W

    def __init__(out self, k: Int):
        if k == 0:
            self.w = W(1)
            return
        try:
            return S(0)
        finally:
            print("fin", self.w.n)


def main():
    var s = S(1)
    print("got", s.w.n)
