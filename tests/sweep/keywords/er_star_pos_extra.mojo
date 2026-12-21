def f(a: Int, *, b: Int):
    pass


def main():
    f(1, 2, b=3)
