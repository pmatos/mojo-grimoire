def e(n: Int) -> Int:
    print("e", n)
    return n


def f(a: List[Int], b: List[Int]):
    print("call", a, b)


def main():
    f(b=[e(3), e(4)], a=[e(1)])
