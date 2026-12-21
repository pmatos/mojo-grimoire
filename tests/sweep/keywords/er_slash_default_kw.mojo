def f(a: Int = 5, /, b: Int = 6):
    print(a, b)


def main():
    f(a=3)
