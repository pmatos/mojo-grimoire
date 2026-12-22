def f(a: Span[Int, _], b: Int):
    print(len(a), b)

def main():
    var xs: List[Int] = [1, 2, 3]
    f(xs[0:1], len(xs[1:]))
