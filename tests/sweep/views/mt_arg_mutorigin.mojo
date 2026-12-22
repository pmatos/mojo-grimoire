def f(s: Span[mut=True, Int, _]):
    s[0] = 5

def main():
    var xs: List[Int] = [1, 2]
    f(xs[1:])
    print(xs)
