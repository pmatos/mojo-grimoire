def f(s: Span[Int, _]):
    s.reverse()

def main():
    var xs: List[Int] = [1, 2]
    f(xs[0:])
