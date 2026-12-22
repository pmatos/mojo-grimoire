def ov(s: Span[Int, _]):
    print("span", len(s))


def ov(s: List[Int]):
    print("list", len(s))


def main():
    var xs: List[Int] = [1, 2, 3]
    ov(xs)
    ov(xs[0:])
    ov(xs[0:2:1])
