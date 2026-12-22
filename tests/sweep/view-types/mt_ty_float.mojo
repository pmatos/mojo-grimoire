def f(s: Span[Float64, _]):
    print(s)

def main():
    var xs: List[Int] = [1, 2]
    f(xs[1:])
