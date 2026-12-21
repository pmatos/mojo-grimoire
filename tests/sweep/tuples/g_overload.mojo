def f(t: Tuple[Int, Int]):
    print("ints")


def f(t: Tuple[Int, Bool]):
    print("mixed")


def main():
    f((1, 2))
    f((1, True))
