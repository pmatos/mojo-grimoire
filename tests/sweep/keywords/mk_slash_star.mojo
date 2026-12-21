def f(a: Int, /, b: Int, *, c: Int):
    print(a, b, c)


def main():
    f(1, c=3, b=2)
