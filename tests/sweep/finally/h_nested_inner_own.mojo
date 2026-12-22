@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def f(n: Int) -> W:
    var w = W(n)
    try:
        try:
            return w^
        finally:
            print("fin")
    finally:
        print("outer")


def main():
    var g = f(2)
    print("got", g.n)
    print("end")
