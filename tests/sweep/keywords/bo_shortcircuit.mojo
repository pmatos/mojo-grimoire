def t(n: Int) -> Bool:
    print("t", n)
    return n > 1


def f(a: Bool, b: Bool):
    print("call", a, b)


def main():
    f(b=t(1) and t(2), a=t(3) or t(4))
