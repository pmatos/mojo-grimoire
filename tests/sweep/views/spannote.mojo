def f(s: Span[Int, _]):
    print(s, len(s))

def main():
    var xs: List[Int] = [1, 2, 3]
    f(xs[1:])
    f(xs)
    var a = xs[1:]
    f(a)
    f(a[1:])
    f([7, 8])
