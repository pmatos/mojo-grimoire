def f(a: Int = 1, *, b: Int, c: Int = 4):
    print(a, b, c)


def main():
    f(b=2)
