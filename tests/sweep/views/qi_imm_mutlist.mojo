def f(a: Span[mut=False, Int, _], mut b: List[Int]):
    print(a, b)

def main():
    var xs: List[Int] = [1, 2, 3]
    f(xs[0:], xs)
