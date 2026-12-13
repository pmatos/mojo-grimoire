def main():
    var xs = List[Int](range(17, -8, -4))
    print(xs, xs[1::2], xs[::-2])
    print(xs[:0:-3], xs[-20:20:3], xs[1:1:-1])
    var ys = List[Int](range(-8, 17, 4))
    print(ys[::-3], ys[::2], ys[20:-20:-2])
