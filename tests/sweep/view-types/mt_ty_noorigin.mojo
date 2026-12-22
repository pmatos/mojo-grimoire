def f(s: Span[Int]):
    print(s)

def main():
    var xs: List[Int] = [1, 2, 3]
    f(xs[1:])
