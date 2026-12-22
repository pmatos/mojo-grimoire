def f(mut n: Int, k: Span[Int, _]):
    n += k[0]

def main():
    var xs: List[Int] = [1, 2, 3]
    var a = xs[0:]
    f(a[0], a)
