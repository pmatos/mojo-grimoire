@fieldwise_init
struct A:
    var n: Int


def f[T: Copyable](a: Int, b: T):
    print("ok")


def main():
    f(b=A(1), a=2)
