def f(a: Int):
    print("pos", a)


def f(*, a: Int):
    print("kw", a)


def main():
    f(1)
    f(a=1)
