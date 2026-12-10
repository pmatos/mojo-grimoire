@fieldwise_init
struct Q(Copyable):
    var n: Int

    def __getitem__(self, i: Int) -> Int:
        return self.n

    def __setitem__(mut self, i: Nope, v: Int):
        self.n = v


def main():
    var q = Q(1)
    print(Q.__getitem__(q, 0))
    var b: Bool = 6
