def f(*, a: Int, b: Int):
    print("first")


def f(*, b: Int, a: Int):
    print("second")


def main():
    f(a=1, b=2)
