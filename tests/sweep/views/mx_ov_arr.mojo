def ov(s: Span[Int, _]):
    print("span", len(s))


def ov(s: List[Int]):
    print("list", len(s))


def main():
    var xs: Array[Int, 3] = [1, 2, 3]
    ov(xs)
