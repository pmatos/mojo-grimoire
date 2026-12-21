def f(t: Tuple[Int]):
    print("one")


def f(t: Tuple[Int, Int]):
    print("two")


def main():
    f((1,))
    f((1, 2))
