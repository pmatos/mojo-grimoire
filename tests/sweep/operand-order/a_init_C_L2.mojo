def bump(mut k: Int) -> Int:
    k += 1
    print("bump", k)
    return k * 100


@fieldwise_init
struct Two(Movable):
    var a: Int
    var b: List[Int]


def main():
    var k = 1
    var p = Two(bump(k), [k, 0])
    print(p.a, p.b)
    print("k", k)
