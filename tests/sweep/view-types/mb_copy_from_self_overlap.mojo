def f(a: Span[mut=True, Int, _], b: Span[Int, _]):
    a.copy_from(b)

def main():
    var xs: List[Int] = [1, 2]
    var ys: List[Int] = [3, 4]
    f(xs[0:], ys[0:])
    print(xs)
