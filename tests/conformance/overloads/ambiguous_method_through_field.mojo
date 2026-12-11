@fieldwise_init
struct S(Copyable, Movable):
    var v: Int

    def m(self, x: Int) -> Int:
        return 1

    def m(self, var x: Int) -> Int:
        return 2
@fieldwise_init
struct W(Copyable, Movable):
    var s: S
def main():
    var w = W(S(1))
    var a = 1
    print(w.s.m(a + 1))
