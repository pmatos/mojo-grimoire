from std.memory import alloc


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
    var a = alloc[M]({length = 1})
    var m = M(1)
    a.unsafe_ptr().unsafe_write(copy=m)
