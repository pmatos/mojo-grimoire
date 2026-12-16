def bump(mut n: Int) -> Int:
    n += 1
    return 2


def main() raises:
    var xs: List[List[Int]] = [[0], [1]]
    var i = 0
    print(xs.index([i], 0, bump(i)))
