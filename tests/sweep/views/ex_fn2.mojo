def f(a: Span[Int, _], b: Span[Int, _]):
    print(len(a), len(b))

def main():
    var xs: List[Int] = [1, 2, 3]
    f(xs[0:1], xs[1:2])
