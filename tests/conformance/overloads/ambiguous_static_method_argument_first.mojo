@fieldwise_init
struct S(Copyable, Movable):
    var x: Int

    def m(self, x: Int) -> Int:
        return 1

    def m(self, var x: Int) -> Int:
        return 2
def g(x: Int) -> Int:
    return x
def main():
    var s = S(1)
    print(S.m(s, g(1, 2)))
