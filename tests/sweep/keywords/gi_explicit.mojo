def f[T: Writable & Copyable](a: T, b: T):
    print(a, b)


def main():
    f[T=Int](b=2, a=1)
    f[Int](b=2, a=1)
