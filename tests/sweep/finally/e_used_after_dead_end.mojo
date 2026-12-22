@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def f() -> W:
    var a = W(1)
    var b = W(2)
    try:
        return W(11)
    finally:
        a = W(12)
    print(b.n)


def main():
    var g = f()
    print("got", g.n)
    print("end")
