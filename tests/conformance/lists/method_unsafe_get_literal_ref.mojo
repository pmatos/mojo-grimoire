def main():
    var xs: List[Int] = [1, 2]
    ref r = xs.unsafe_get([1])
    r = 7
    print(xs[1])
