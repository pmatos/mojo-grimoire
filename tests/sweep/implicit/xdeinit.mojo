@fieldwise_init
struct D(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, *, copy: Self):
        print("dcopy", copy.n)
        self.n = copy.n + 100

    def __init__(out self, *, deinit move: Self):
        print("dmove", move.n)
        self.n = move.n + 10

    def __deinit__(deinit self):
        print("ddel", self.n)


struct DD(ImplicitlyCopyable):
    var n: Int

    @implicit
    def __init__(out self, deinit d: D):
        print("convdd", d.n)
        self.n = d.n


def main():
    var o: DD = D(4)
    print("s", o.n)
