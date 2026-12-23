struct T(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __deinit__(deinit self):
        print("del", self.n)


struct P(Movable):
    var b: Bool
    var t: T

    def __init__(out self, b: Bool, n: Int):
        self.b = b
        self.t = T(n)

    def __deinit__(deinit self):
        print("pdel", self.b)

    def get(self) -> Bool:
        return self.b


def main():
    var u = P(True, 1)
    if u.b or u.get():
        u = P(False, 2)
    else:
        u.t = T(3)
    print(u.b)
