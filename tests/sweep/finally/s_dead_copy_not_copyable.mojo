@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def f(b: W) -> W:
    try:
        return b
    finally:
        print("fin")
        return W(5)


def main():
    var b = W(1)
    var g = f(b)
    print("got", g.n)
    print(b.n)
    print("end")
