def main():
    var xs: List[Int] = [1, 2, 3]
    xs.swap_elements(0, 2)
    print(xs[0], xs[1], xs[2])
    xs.swap_elements(1, 1)
    print(xs[0], xs[1], xs[2])
    var r = xs.swap_elements(2, 0)
    print(xs[0], xs[1], xs[2])
    var i = 1
    xs.swap_elements(i, len(xs) - 1)
    print(xs[0], xs[1], xs[2])
    var bs: List[Bool] = [True, False]
    bs.swap_elements(0, 1)
    print(bs[0], bs[1])
