def two(mut a: Int, t: Tuple[Int, Int]):
    a = 8
    print(t)


def main():
    var t = (1, 2)
    two(t[0], t)
