def main():
    var xs: List[Int] = [1, 2, 3]
    ref y = xs[0]
    xs.reserve(13)
    print(y)
