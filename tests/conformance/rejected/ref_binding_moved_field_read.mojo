@fieldwise_init
struct S(Movable):
    var k: Int


@fieldwise_init
struct Pair(Movable):
    var a: S
    var b: S


def main():
    var p = Pair(S(7), S(8))
    var u = p.a^
    ref t = p.a
    print(u.k, t.k, p.b.k)
    p.a = S(9)
