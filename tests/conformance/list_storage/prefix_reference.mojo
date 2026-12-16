def main():
    var xs: List[Int] = [1, 2]
    ref y = xs[0]
    xs._len = 1
    print(y)
