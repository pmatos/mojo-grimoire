def f(a: Span[Int, _], xs: List[Int]):
    print(a, xs)

def main():
    var xs: List[Int] = [1, 2, 3]
    var ys: List[Int] = [1, 2, 3]
    f(xs[0:1], ys)
