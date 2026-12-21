def f(a: Int):
    print(1)


def f(a: Int, b: Int):
    print(2)


def f(a: Int, *, c: Int):
    print(3)


def main():
    f(1)
    f(b=1, a=2)
    f(c=1, a=2)
    f(1, c=2)
    f(1, 2)
