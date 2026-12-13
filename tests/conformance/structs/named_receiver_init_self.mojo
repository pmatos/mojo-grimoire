struct T(Copyable):
    var n: Int

    def __init__(out self, k: Int):
        self.n = k


def main():
    var u = T(7)
    print(u.n)
