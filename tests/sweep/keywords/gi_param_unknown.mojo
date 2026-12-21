def f[T: Writable & Copyable](a: T):
    print(a)


def main():
    f[U=Int](a=1)
