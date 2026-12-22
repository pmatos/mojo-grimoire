def f(s: Span[mut=True, Int, _]):
    s[0] = 5

def g(xs: List[Int]):
    f(xs[1:])

def main():
    var xs: List[Int] = [1, 2]
    g(xs)
