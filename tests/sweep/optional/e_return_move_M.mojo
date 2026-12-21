struct M(Movable):
    var n: Int

    def __init__(out self, n: Int):
        print("new", n)
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)

    def bump(mut self):
        self.n += 10


def f() -> Optional[M]:
    var x = M(1)
    print("in")
    return x^


def main():
    var o = f()
    print("e", o.value().n)
