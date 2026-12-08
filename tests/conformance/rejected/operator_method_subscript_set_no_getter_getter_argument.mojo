@fieldwise_init
struct S(Copyable):
    var n: Int

    def __setitem__(mut self, i: Int, v: Int):
        self.n = v


@fieldwise_init
struct W(Copyable):
    var k: Int

    def __getitem__(self, i: S) -> Int:
        return self.k


def main():
    var w = W(1)
    var s = S(1)
    print(w[s[0]])
