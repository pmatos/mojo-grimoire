@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def f(ref a: W, ref b: W) -> ref [a, b] W:
    try:
        return a
    finally:
        print("fin")
        return b


def main():
    var a = W(1)
    var b = W(2)
    ref g = f(a, b)
    print("got", g.n)
    print("end")
