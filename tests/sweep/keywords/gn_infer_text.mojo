@fieldwise_init
struct A(Copyable):
    var n: Int


def f[T: Copyable, U: Copyable](a: T, b: U):
    print("ok")


def main():
    f(b=A(1), a=2)
