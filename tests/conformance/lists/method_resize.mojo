def main():
    var xs: List[Int] = [1, 2, 3]
    xs.resize(5, 7)
    print(len(xs), xs[0], xs[2], xs[3], xs[4])
    xs.resize(1, 0)
    print(len(xs), xs[0])
    var r = xs.resize(1, 9)
    print(len(xs), xs[0])
    xs.resize(0, 9)
    print(len(xs))
    xs.resize(2, len(xs) + 4)
    print(len(xs), xs[0], xs[1])
    var bs: List[Bool] = [True]
    bs.resize(3, False)
    print(len(bs), bs[0], bs[2])
