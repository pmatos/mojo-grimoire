def f(a: ImmSpan[Int, _], b: MutSpan[Int, _]):
    b[0] = a[0]

def main():
    var xs: List[Int] = [1, 2, 3]
    var ys: List[Int] = [4]
    f(xs[1:], ys)
    print(ys)
