def f[A: Copyable & Writable](x: A):
    print(x)


def main():
    f((1, True))
