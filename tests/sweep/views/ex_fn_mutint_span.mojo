def f(mut a: Int, b: Span[Int, _]):
    print(a, len(b))

def main():
    var xs: List[Int] = [1, 2, 3]
    f(xs[1], xs[1:2])
