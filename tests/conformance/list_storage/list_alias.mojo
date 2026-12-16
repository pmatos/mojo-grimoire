def main():
    var xs: List[Int] = [1, 2, 3]
    ref r = xs
    r._len -= 1
    print(xs)
