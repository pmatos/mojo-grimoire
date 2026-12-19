struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


@fieldwise_init
struct P(Movable):
    var t: T


def fvr(var a: T) raises:
    print("in", a.n)
    raise Error("no")


def main():
    var x = T(1)
    print("go")
    try:
        fvr(x^)
    except:
        print("caught")
    print("then", x.n)
    print("end")
