def f(t: Tuple[Optional[Int], Int]):
    print(t)


def main():
    f((1, 2))
    f((None, 2))
