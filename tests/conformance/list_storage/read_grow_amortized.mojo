def show(xs: List[Int]):
    xs._grow_amortized(4)


def main():
    var xs: List[Int] = [1, 2, 3]
    show(xs)
