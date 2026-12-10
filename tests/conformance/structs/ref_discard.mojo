struct M(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del M", self.n)


def make(r: M) -> M:
    return M(r.n + 10)


def main():
    var x = 1
    ref _ = x
    ref _ = 5
    var b = M(1)
    ref _ = make(b)
    var a = M(2)
    ref _ = a
    print(a.n, x)
