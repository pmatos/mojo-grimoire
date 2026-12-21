struct S(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n


def main():
    var s = S(1)
    var t = S(copy=s)
    print(t.n)
