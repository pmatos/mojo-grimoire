def f(n: Int, s: Span[Int, _]):
    print(n, s)

def main():
    var xs: List[Int] = [1, 2, 3]
    f(xs.pop(), xs[0:])
