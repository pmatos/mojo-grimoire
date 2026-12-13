def main():
    var xs: List[Int] = [1, 2, 3]
    ref r = xs.unsafe_get([[2 - 1]])
    r = 8
    print(xs[1])
