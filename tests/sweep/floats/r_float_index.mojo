def at(a: Float64, b: Float64, s: Float64, i: Int) -> Float64:
    var r = range(a, b, s)
    return r[i]


def main():
    var r = range(0.1, 90.0, 0.1)
    print(r[5], r[8], r[-1], r[1000])
    var xs: List[Float64] = [0.1, 90.0, 0.2]
    print(at(xs[0], xs[1], xs[2], 6), at(xs[0], xs[1], xs[2], 7))
    var s = range(Float32(0.1), 90.0, 0.1)
    print(s[3], s[7], s.__getitem__(9))
    for x in range(xs[0], 1.5, xs[2]):
        print(x)
