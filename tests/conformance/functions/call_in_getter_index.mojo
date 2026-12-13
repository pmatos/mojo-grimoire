def inc(x: Int) -> Int:
    return x + 1


def dec(x: Int) -> Int:
    return x - 1


def main():
    var ys: List[Int] = [10, 20]
    var g = inc
    print(ys[g(0)])
