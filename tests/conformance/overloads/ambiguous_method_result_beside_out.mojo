@fieldwise_init
struct S(Copyable, Movable):
    var x: Int
@fieldwise_init
struct T(Copyable, Movable):
    var v: Int

    def m(self) -> S:
        return S(1)

    def m(self, out r: S):
        r = S(2)
def main():
    var t = T(1)
    var s = t.m()
    print(s.x)
