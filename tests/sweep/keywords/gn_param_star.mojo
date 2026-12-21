def f[n: Int, *, m: Int = 3](a: Int):
    print(n, m, a)


def main():
    f[1, m=2](a=1)
    f[1](1)
