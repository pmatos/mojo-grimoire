def main():
    var xs: List[Int] = [1, 2, 3]
    xs.unsafe_set(1, 9)
    print(xs[0], xs[1], xs[2])
    var r = xs.unsafe_set(0, xs[2])
    print(xs[0], xs[1], xs[2])
    var ys: List[List[Int]] = [[1], [2, 3]]
    var e: List[Int] = [7, 8, 9]
    ys.unsafe_set(0, e^)
    print(len(ys[0]), ys[0][2])
