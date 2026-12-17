def idx(i: Int) -> Int:
    print("idx", i)
    return i


def main():
    var xs: List[Int] = [1, 2]
    var ys: List[Int] = [0, 0]
    xs[idx(5)][ys[idx(9)]] += 1
    print(xs)
