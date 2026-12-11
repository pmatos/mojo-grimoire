struct D(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("drop", self.n)


def f(var a: D) -> ref [a] D:
    print("in f", a.n)
    return a


def g(var a: D) -> ref [a] D:
    a.n = 7
    return a


def main():
    var d = D(1)
    ref r = g(d^)
    print("after")
    d = D(2)
    print(r.n)
