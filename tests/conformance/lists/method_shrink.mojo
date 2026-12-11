def main():
    var xs: List[Int] = [1, 2, 3, 4]
    xs.shrink(4)
    print(len(xs))
    var r = xs.shrink(3)
    print(len(xs), xs[2])
    while len(xs) > 1:
        xs.shrink(len(xs) - 1)
        print(len(xs), xs[0])
    xs.shrink(0)
    print(len(xs))
