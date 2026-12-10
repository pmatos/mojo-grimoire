struct M(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del M", self.n)


def make(r: M) -> M:
    return M(r.n + 10)


def main():
    var b = M(1)
    _: M = make(b)
    var c = M(2)
    var _: M = make(c)
    _: M = M(3)
    print("mid")
    var _: M = M(4)
    _: M
    var _: M
    print("end")
