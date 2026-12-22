def f(xs: List[Int]) -> Span[Int, origin_of(xs["element"])]:
    return xs[1:]

def main():
    var xs: List[Int] = [1, 2, 3]
    print(f(xs))
