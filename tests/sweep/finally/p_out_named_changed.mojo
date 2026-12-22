@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def f(out r: W):
    try:
        r = W(1)
        return
    finally:
        print("fin", r.n)
        r = W(2)


def main():
    var g = f()
    print("got", g.n)
    print("end")
