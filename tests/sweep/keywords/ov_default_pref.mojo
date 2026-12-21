def f(a: Int):
    print("1", a)


def f(a: Int, b: Int = 2):
    print("2", a)


def main():
    f(a=1)
    f(1)
