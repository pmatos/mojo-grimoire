def ov(s: Span[Int, _]):
    print("span", len(s))


def ov(s: Array[Int, 3]):
    print("array", len(s))


def main():
    ov([1, 2, 3])
