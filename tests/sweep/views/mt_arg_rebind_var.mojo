def f(var s: Span[Int, _]):
    s = s[1:]
    print(s)

def main():
    var xs: List[Int] = [1, 2, 3]
    f(xs[1:])
