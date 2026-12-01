struct S(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def print(self):
        print(self.n)


def main():
    var s = S(3)
    s.print()
