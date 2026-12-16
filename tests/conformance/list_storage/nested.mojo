def main():
    var xs: List[List[Int]] = [[1, 2]]
    xs[0]._len = 1
    xs[0]._unchecked_grow(3, 8)
    print(xs, xs[0].capacity())
