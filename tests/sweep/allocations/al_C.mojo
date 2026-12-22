from std.memory import alloc


struct C(Copyable):
    var n: Int

    def __init__(out self, n: Int):
        print("new", n)
        self.n = n

    def __init__(out self, *, copy: Self):
        print("copy", copy.n)
        self.n = copy.n + 100

    def __deinit__(deinit self):
        print("del", self.n)


def main():
    var a = alloc[C]({length = 1})
    var m = C(1)
    a.unsafe_ptr().unsafe_write(m)
