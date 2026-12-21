def f(t: Tuple[Int, Bool]):
    t[0] = 3
    print(t)


def main():
    f((1, True))
