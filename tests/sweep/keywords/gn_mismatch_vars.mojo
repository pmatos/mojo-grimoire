def f[T: Copyable](a: T, b: T):
    print("ok")


def main():
    var s = String("s")
    var n = 2
    f(b=s, a=n)
