struct M(Movable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __deinit__(deinit self):
        print("del M", self.n)
    def __bool__(self) -> Bool:
        return self.n > 0


def mkm(n: Int) -> M:
    print("mkm", n)
    return M(n)


def main():
    var _ = mkm(1)
    _ = mkm(2)
    var _ = mkm(3)
    print("end")
