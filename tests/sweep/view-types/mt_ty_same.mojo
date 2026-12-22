def f(s: Span[Int, _]) -> Span[Int, s.origin]:
    return s[1:]

def main():
    var xs: List[Int] = [1, 2, 3]
    var a = f(xs[0:])
    a[0] = 8
    print(xs)
