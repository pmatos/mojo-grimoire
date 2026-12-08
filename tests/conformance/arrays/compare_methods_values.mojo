def bump(mut a: Array[Int, 1]) -> Int:
    a[0] = 0
    return 0


@fieldwise_init
struct H(Movable):
    var a: Array[Int, 2]


def main():
    var a = [1]
    print(a.__eq__([bump(a)]))
    var p = [1, 2]
    var q = [1, 3]
    print(p.__le__(q), p.__ne__(q), len(p), len(q))
    var h = H([1, 2])
    var g = H([1, 3])
    print(h.a.__lt__(g.a), h.a.__ne__(g.a))
    var b = [2]
    print(a.__lt__(b^), len(b))
