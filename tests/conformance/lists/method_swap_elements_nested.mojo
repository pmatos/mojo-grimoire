def main():
    var xs: List[List[Int]] = [[1], [2, 3], []]
    xs.swap_elements(0, 1)
    print(len(xs[0]), len(xs[1]), xs[1][0], xs[0][1])
