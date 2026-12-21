def f(*xs: Int, sep: Int):
    print(len(xs), sep)


def main():
    f(1, 2, sep=3)
    f(sep=3)
