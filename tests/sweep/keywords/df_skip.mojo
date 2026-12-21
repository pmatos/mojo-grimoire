def f(a: Int = 1, b: Int = 2, c: Int = 3):
    print(a, b, c)


def main():
    f(b=9)
    f(c=9)
    f(7, c=9)
    f()
