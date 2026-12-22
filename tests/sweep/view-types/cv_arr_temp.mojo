def sp(s: Span[Int, _]):
    print("sp", s)


def ma(n: Int) -> Array[Int, 3]:
    print("ma", n)
    return [n, n + 1, n + 2]


def main():
    sp(ma(1))
    sp(ma(1)[1:])
