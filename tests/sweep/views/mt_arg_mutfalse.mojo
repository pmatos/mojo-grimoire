def f(s: Span[mut=False, Int, _]):
    print(s)

def main():
    var xs: List[Int] = [1, 2]
    f(xs[1:])
