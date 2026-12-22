@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def f(out r: W):
    try:
        return
    finally:
        print("fin")
        r = W(2)


def main():
    var g = f()
    print("got", g.n)
    print("end")
