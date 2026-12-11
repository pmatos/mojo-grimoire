def main():
    var xs: List[Int] = [1, 2]
    xs.resize(3, xs[0] + 0)
    var a = xs[1]
    xs.resize(4, a)
    xs.resize(xs[0] + 4, 7)
    print(len(xs), xs[2], xs[3], xs[4])
