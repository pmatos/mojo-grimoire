@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def use(w: W):
    print("use", w.n)


def f(mut a: W) -> W:
    try:
        return a^
    finally:
        print("fin")
        a = W(2)


def main():
    var a = W(1)
    var g = f(a)
    print("got", g.n)
    use(a)
    print("end")
