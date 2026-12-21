def f(a: Int, b: Bool):
    print("first", a, b)


def f(b: Bool, a: Int):
    print("second", a, b)


def main():
    f(a=1, b=True)
