@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


struct S:
    var w: W

    def __init__(out self):
        self.w = W(1)

    def into(deinit self) -> W:
        try:
            return self.w^
        finally:
            print("fin")


def main():
    var s = S()
    var g = s^.into()
    print("got", g.n)
    print("end")
