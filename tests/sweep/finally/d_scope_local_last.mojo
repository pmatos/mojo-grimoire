@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def f() -> W:
    try:
        var i = W(4)
        var j = W(5)
        print("try")
        return i^
    finally:
        print("fin")


def main():
    var g = f()
    print("got", g.n)
    print("end")
