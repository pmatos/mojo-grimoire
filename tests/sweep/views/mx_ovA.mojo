def ov(s: Span[Int, _]):
    print("span", len(s))


def ov(s: Array[Int, 3]):
    print("array", len(s))


def main():
    var xs: Array[Int, 3] = [1, 2, 3]
    var ys: List[Int] = [1, 2]
    ov(xs)
    ov(xs[1:])
    ov(ys)
