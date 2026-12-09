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
    var _ = make(b)
    print("end")
