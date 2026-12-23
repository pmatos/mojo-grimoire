from std.ffi import c_int, external_call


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
    var m = M(3)
    _ = external_call["labs", Int](m)
    print("after")
