def direct(a: Float64, b: Float64, c: Float64) -> Float64:
    return a * b + c


def through(a: Float64, b: Float64, c: Float64) -> Float64:
    var p = a * b
    p += c
    return p


def single(a: Float32, b: Float32, c: Float32) -> Float32:
    return a * b - c


def main():
    var xs: List[Float64] = [5.0, 0.1, 0.1, 0.01]
    print(direct(xs[0], xs[1], xs[2]), through(xs[0], xs[1], xs[2]))
    print(direct(xs[1], xs[2], -xs[3]), xs[3] - xs[1] * xs[2])
    var ys: List[Float32] = [0.1, 0.1, 0.01]
    print(single(ys[0], ys[1], ys[2]))
    var total = 0.0
    var zs: List[Float64] = [0.1, 0.2, 0.3, 0.7]
    for z in zs:
        total += z * z
    print(total)
