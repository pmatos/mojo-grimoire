def f(b: Span[Int, _], a: List[Int]):
    print(len(a), len(b))

def main():
    var xs: List[Int] = [1, 2, 3]
    f(xs[1:2], xs)
