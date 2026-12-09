struct M(Movable):
    var n: Int
    def __init__(out self, n: Int):
        self.n = n
    def __deinit__(deinit self):
        print("del M", self.n)
    def __bool__(self) -> Bool:
        return self.n > 0


struct S(Movable):
    var f: M
    def __init__(out self, n: Int):
        self.f = M(n)


def main():
    var s = S(4)
    var _ = s.f
    print("mid")
