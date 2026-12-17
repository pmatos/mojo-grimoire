def bump(mut k: Int) -> Int:
    k += 1
    print("bump", k)
    return k * 100


@fieldwise_init
struct Two(Movable):
    var a: List[Int]
    var b: Int


def main():
    var k = 1
    var p = Two([k, 0], bump(k))
    print(p.a, p.b)
    print("k", k)
