def bump(mut n: Int) -> Int:
    n += 1
    return 2


def main() raises:
    var xs: List[Int] = [2, 2]
    var i = 0
    print(xs.index(2, i, bump(i)))
