def f[T: Copyable](a: T, b: T):
    print("ok")


def main():
    f(b="s", a=2)
