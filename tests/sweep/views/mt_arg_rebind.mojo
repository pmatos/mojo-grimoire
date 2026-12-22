def f(s: Span[Int, _]):
    s = s[1:]

def main():
    var xs: List[Int] = [1, 2]
    f(xs[1:])
