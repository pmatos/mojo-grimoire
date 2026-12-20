def f(x: Int, twice: Bool = False) -> Int:
    if twice:
        return x * 2
    return x


def main():
    print(f(3))
    print(f(3, True))
