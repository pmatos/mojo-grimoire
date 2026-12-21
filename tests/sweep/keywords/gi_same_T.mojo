def f[T: Writable & Copyable](a: T, b: T):
    print(a, b)


def main():
    f(b=1, a=2.5)
