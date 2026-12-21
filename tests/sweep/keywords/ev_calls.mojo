def e(n: Int) -> Int:
    print("e", n)
    return n


def f(a: Int, b: Int, c: Int):
    print("call", a, b, c)


def main():
    f(c=e(3), a=e(1), b=e(2))
