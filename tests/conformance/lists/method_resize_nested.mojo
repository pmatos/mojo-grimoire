def main():
    var xs: List[List[Int]] = [[1]]
    var e: List[Int] = [4, 5]
    xs.resize(3, e)
    print(len(xs), len(xs[1]), xs[2][1], len(e))
    xs[1].append(6)
    print(len(xs[1]), len(xs[2]))
    xs.resize(1, e)
    print(len(xs), len(xs[0]))
