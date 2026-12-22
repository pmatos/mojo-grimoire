def ov(s: Span[Int, _]):
    print("span", len(s))


def ov(s: List[Int]):
    print("list", len(s))


def main():
    ov([1, 2])
