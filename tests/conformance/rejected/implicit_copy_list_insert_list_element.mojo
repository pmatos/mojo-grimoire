def main():
    var xs: List[List[Int]] = [[1], [2]]
    xs.insert(0, xs[1])
    print(len(xs))
