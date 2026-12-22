def f(c: Bool, a: Bool, b: Bool):
    ref r = a if c else b
    print(r)


def main():
    f(True, True, False)
