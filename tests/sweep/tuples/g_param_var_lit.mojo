def f(var t: Tuple[Int, Bool]):
    t[0] = 7
    print(t)


def main():
    f((1, True))
