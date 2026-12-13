def f(mut xs: List[Int]):
    xs^.__deinit__()


def main():
    var xs: List[Int] = [1]
    f(xs)
