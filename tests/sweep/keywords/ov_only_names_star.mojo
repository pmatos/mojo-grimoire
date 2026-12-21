def f(*, a: Int):
    print("a", a)


def f(*, b: Int):
    print("b", b)


def main():
    f(a=1)
    f(b=1)
