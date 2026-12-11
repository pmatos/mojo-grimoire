struct D(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("drop", self.n)


def f(var a: D) -> ref [a] D:
    print("in f", a.n)
    return a


def main():
    var d = D(1)
    ref r = f(d^)
    print("bound")
    d = D(2)
    print(r.n)
    print("end")
