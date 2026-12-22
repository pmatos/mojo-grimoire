def f(s: Span[Int, _], n: Int):
    print(s, n)

def main():
    var xs: List[Int] = [1, 2, 3]
    f(xs[0:], xs.pop())
