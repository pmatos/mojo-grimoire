def f() -> Span[Int, _]:
    var xs: List[Int] = [1, 2, 3]
    return xs[1:]

def main():
    print(f())
