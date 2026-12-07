@fieldwise_init
struct S(Copyable):
    var n: Int

    def __setitem__(mut self, i: Int, v: Int):
        self.n = v


def main():
    var s = S(1)
    ref r = s[0]
    print(1)
