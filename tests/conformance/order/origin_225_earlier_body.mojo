def h():
    g(1)


def f(a: Int) -> ref [a] Int:
    g(1)
    return a


def g(x: Nope):
    pass


def main():
    print(1)
