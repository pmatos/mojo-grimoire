struct MI(ImplicitlyCopyable):
    var n: Int

    def __init__(out self, n: Int):
        self.n = n

    @implicit
    def __init__(out self, *, deinit move: Self):
        print("move")
        self.n = move.n


def main():
    var a = MI(1)
    var b = a^
    print(b.n)
