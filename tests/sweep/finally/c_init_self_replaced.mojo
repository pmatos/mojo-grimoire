@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


struct S:
    var w: W

    def __init__(out self, k: Int):
        self.w = W(1)
        try:
            print("try")
            return
        finally:
            print("fin", self.w.n)
            self.w = W(2)
            print("set")


def main():
    var s = S(1)
    print("got", s.w.n)
