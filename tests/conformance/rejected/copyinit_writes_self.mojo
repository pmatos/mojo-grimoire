struct T(Copyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __copyinit__(out self, other: Self):
        self.n = other.n


def main():
    var t = T(1)
    var u = t.copy()
    print(u.n)
