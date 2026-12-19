struct T(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)

    def addto(mut self, o: T):
        self.n += o.n
        print("in", self.n, o.n)


@fieldwise_init
struct P(Movable):
    var t: T


def main():
    var x = T(1)
    print("go")
    x.addto(x)
    print("then", x.n)
    print("end")
