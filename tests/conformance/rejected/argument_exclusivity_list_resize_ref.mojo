def main():
    var xs: List[Int] = [1, 2]
    ref r = xs[0]
    xs.resize(3, r)
    print(len(xs), xs[2])
