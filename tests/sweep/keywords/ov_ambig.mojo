def f(a: Int, b: Int = 1):
    print("2", a)


def f(a: Int, c: Bool = True):
    print("3", a)


def main():
    f(a=1)
