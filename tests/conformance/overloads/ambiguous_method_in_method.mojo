@fieldwise_init
struct S(Copyable, Movable):
    var v: Int

    def m(self, x: Int) -> Int:
        return 1

    def m(self, var x: Int) -> Int:
        return 2
    def k(self) -> Int:
        var a = 1
        return self.m(a + 1)
def main():
    var s = S(1)
    print(s.k())
