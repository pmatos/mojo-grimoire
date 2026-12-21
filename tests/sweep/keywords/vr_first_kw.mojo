def f(a: Int, *xs: Int):
    print(a, len(xs))


def main():
    f(a=1)
