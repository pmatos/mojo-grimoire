def f(a: Int = 1, /, b: Int = 2):
    print(a, b)


def main():
    f(b=3)
