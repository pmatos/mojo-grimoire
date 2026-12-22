def f(mut a: Span[Int, _], b: List[Int]):
    pass

def main():
    var xs: List[Int] = [1]
    f(xs[0:], xs)
