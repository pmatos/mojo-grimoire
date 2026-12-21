def f(*, a: Int = 1, b: Int):
    print(a, b)


def main():
    f(b=3)
