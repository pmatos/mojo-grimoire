def inc(x: Int) -> Int:
    return x + 1


def k(ref h: def(Int) thin -> Int) -> Int:
    return h(1)


def main():
    print(k(inc))
