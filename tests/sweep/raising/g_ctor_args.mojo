@fieldwise_init
struct W(Movable):
    var n: Int

    def __deinit__(deinit self):
        print("del", self.n)


def bad() raises -> Int:
    print("raise")
    raise Error("e")


struct P(Movable):
    var a: W
    var b: W

    def __init__(out self, var a: W, var b: W) raises:
        print("init", a.n, b.n)
        raise Error("p")


def main():
    try:
        var p = P(W(1), W(2))
        print(p.a.n)
    except:
        print("handler")
    print("end")
