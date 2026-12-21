def f[T: Writable](a: T, b: Int):
    print(a, b)


def main():
    f(b=1, a="hi")
