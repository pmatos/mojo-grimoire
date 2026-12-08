struct T(Copyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __moveinit__(out self, deinit existing: Self):
        self.n = existing.n
        return 5


def main():
    var t = T(1)
    var u = t^
    print(u.n)
