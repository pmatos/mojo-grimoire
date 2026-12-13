def grow(mut a: List[Int]):
    a.append(1)


def main():
    var xs: List[Int] = [1, 2, 3]
    grow(xs[::1])
