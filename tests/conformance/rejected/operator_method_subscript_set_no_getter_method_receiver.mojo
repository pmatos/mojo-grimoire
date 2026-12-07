@fieldwise_init
struct S(Copyable):
    var n: Int

    def __setitem__(mut self, i: Int, v: Int):
        self.n = v

    def m(self) -> Int:
        return self.n


def main():
    var s = S(1)
    print(s[0].m())
