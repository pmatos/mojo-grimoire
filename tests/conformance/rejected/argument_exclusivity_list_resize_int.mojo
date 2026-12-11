def main():
    var xs: List[Int] = [1, 2]
    xs.resize(3, xs[0])
    print(len(xs), xs[2])
