def f(a: Span[mut=False, Int, _], b: Span[mut=False, Int, _]):
    print(a, b)

def main():
    var xs: List[Int] = [1, 2, 3]
    f(xs[0:], xs[1:])
    f(xs, xs)
