def show(xs: List[Int]):
    xs._unchecked_grow(5, 7)


def main():
    var xs: List[Int] = [1, 2, 3]
    show(xs)
