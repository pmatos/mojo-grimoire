@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


struct S:
    var w: W

    def __init__(out self):
        self.w = W(1)

    def swap(mut self) -> W:
        try:
            return self.w^
        finally:
            self.w = W(2)


def main():
    var s = S()
    var g = s.swap()
    print("got", g.n, s.w.n)
    print("end")
