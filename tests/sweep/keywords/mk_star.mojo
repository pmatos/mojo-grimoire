def f(a: Int, *, b: Int):
    print(a, b)


def main():
    f(1, b=2)
    f(b=2, a=1)
