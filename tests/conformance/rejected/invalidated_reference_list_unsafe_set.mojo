def main():
    var xs: List[Int] = [1, 2]
    ref r = xs[0]
    xs.unsafe_set(1, 3)
    print(r)
