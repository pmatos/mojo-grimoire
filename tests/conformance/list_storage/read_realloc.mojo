def show(xs: List[Int]):
    xs._realloc(8)


def main():
    var xs: List[Int] = [1, 2, 3]
    show(xs)
