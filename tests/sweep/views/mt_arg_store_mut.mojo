def f(mut s: Span[Int, _]):
    s[0] = 5

def main():
    var xs: List[Int] = [1, 2]
    var a = xs[1:]
    f(a)
    print(xs)
