def f(n: Int) -> Int:
    return n + 1


def main():
    var t = (f, 1)
    print(t[0](2))
