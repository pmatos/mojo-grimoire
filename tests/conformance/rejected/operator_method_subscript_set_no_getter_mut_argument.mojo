@fieldwise_init
struct S(Copyable):
    var n: Int

    def __setitem__(mut self, i: Int, v: Int):
        self.n = v


def f(mut x: Int):
    x = 1


def main():
    var s = S(1)
    f(s[0])
