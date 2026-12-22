def sp(s: Span[Int, _]):
    print("sp", s)


def main():
    var xs: Array[Int, 3] = [1, 2, 3]
    sp(xs)
    sp(xs[1:])
