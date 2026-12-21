def num(n: Int) -> Int:
    print("num", n)
    return n


def main():
    print((num(1), num(2))[0], num(3))
