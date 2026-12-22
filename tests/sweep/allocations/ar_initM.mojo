from std.memory import ArcPointer


struct M(Movable):
    var n: Int

    def __init__(out self, n: Int):
        print("new", n)
        self.n = n

    def __init__(out self, *, deinit move: Self):
        print("move", move.n)
        self.n = move.n

    def __deinit__(deinit self):
        print("del", self.n)


def main():
    var a = ArcPointer(M(1))
    print("made")
