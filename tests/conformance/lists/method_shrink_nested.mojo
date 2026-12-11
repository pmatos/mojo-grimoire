def main():
    var xs: List[List[Int]] = [[1], [2, 3], []]
    xs.shrink(2)
    print(len(xs), len(xs[1]))
