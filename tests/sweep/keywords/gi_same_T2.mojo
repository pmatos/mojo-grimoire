def f[T: Writable & Copyable](a: T, b: T):
    print(a, b)


def main():
    f(b=2.5, a=1)
