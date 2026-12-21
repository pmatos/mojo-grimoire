struct S(Movable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    def __init__(out self, *, deinit move: Self):
        print("move")
        self.n = move.n


def main():
    var s = S(1)
    var t = S(move=s^)
    print(t.n)
