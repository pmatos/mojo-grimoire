def f(a: Int, o: Optional[Int], b: Optional[Bool]):
    print(a, o, b)


def main():
    f(1, 2, None)
    f(1, None, True)
