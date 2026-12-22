def ov(s: Span[Int, _]):
    print("span", len(s))


def ov(s: Int):
    print("int", s)


def main():
    var ys: List[Int] = [1, 2]
    ov(ys[0:])
    ov(ys[0])
    ov(ys)
