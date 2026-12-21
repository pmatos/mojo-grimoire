def f(a: Int):
    print("a", a)


def f(b: Int, c: Int = 1):
    print("b", b)


def main():
    f(a=1)
    f(b=1)
