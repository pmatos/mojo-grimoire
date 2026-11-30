@fieldwise_init
struct T(Movable):
    var n: Int

@fieldwise_init
struct S(Movable):
    var t: T

def main():
    var s = S(T(1))
    print(s.t.n(1, 2))
