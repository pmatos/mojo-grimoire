def main():
    var xs: List[Int] = [1, 2]
    ref r = xs[0]
    xs.insert(0, 5)
    print(r)
