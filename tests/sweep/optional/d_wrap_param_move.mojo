struct M(Movable):
    var n: Int

    def __init__(out self, n: Int):
        print("new", n)
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)

    def bump(mut self):
        self.n += 10


def f(var o: Optional[M]):
    print("in", o.value().n)


def main():
    var x = M(1)
    print("s")
    f(x^)
    print("e")
