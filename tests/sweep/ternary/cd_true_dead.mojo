def e(n: Int) -> Int:
    print("e", n)
    return n


def main():
    print(e(1) if True else e(2))
    print(e(1) if False else e(2))
