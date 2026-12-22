def flag(b: Bool) -> Bool:
    print("flag", b)
    return b


def e(n: Int) -> Int:
    print("e", n)
    return n


def f(a: Bool, b: Bool):
    print(e(1) if flag(a) else e(2) if flag(b) else e(3))


def main():
    f(True, True)
    f(False, True)
    f(False, False)
