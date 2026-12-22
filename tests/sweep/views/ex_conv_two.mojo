def f(a: Span[Int, _], b: Span[Int, _]):
    print(a)
    print(b)

def main():
    var xs: List[Int] = [1, 2, 3]
    f(xs, xs)
