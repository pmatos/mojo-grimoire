def f(a: Int, b: Int = 2, c: Int = 3):
    print(a, b, c)


def main():
    f(c=5, a=1)
