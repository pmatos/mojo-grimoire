def g(x: Int) -> Int:
    return x
@fieldwise_init
struct S(Copyable, Movable):
    var v: Int

    def m(self, x: Int) -> Int:
        return 1

    def m(self, var x: Int) -> Int:
        return 2
def main():
    var s = S(1)
    print(s.m(g(1, 2)))
