def f(a: Int, /, b: Int):
    print(a, b)


def main():
    f(1, b=2)
    f(1, 2)
