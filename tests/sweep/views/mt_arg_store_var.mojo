def f(var s: Span[Int, _]):
    s[0] = 5

def main():
    var xs: List[Int] = [1, 2]
    f(xs[1:])
