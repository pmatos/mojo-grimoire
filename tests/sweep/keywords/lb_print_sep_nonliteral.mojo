def e(n: Int) -> Int:
    print("e", n)
    return n


def s(n: Int) -> String:
    print("s", n)
    return String(n)


def main():
    print(e(1), e(2), end=s(3) + "\n", sep=s(4))
