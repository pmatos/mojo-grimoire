def f(c: Bool, a: Int, b: Int):
    ref r = a if c else b
    print(r)


def main():
    f(True, 1, 2)
