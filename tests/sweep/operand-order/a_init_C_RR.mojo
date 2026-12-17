def bump(mut k: Int) -> Int:
    k += 1
    print("bump", k)
    return k * 100


def idr(ref x: Int) -> ref[x] Int:
    return x


@fieldwise_init
struct Two(Movable):
    var a: Int
    var b: Int


def main():
    var k = 1
    var p = Two(bump(k), idr(k))
    print(p.a, p.b)
    print("k", k)
