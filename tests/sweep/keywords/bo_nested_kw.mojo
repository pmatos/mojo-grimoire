def e(n: Int) -> Int:
    print("e", n)
    return n


def g(p: Int, q: Int) -> Int:
    print("g", p, q)
    return p + q


def f(a: Int, b: Int):
    print("call", a, b)


def main():
    f(b=g(q=e(1), p=e(2)), a=g(q=e(3), p=e(4)))
