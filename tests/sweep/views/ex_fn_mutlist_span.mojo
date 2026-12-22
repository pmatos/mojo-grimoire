def f(mut a: List[Int], b: Span[Int, _]):
    print(len(a), len(b))

def main():
    var xs: List[Int] = [1, 2, 3]
    f(xs, xs[1:2])
