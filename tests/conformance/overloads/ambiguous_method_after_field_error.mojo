@fieldwise_init
struct S(Copyable, Movable):
    var v: Int

    def m(self, x: Int) -> Int:
        return 1

    def m(self, var x: Int) -> Int:
        return 2
def main():
    var s = S(1)
    var a = 1
    print(s.nope)
    print(s.m(a + 1))
