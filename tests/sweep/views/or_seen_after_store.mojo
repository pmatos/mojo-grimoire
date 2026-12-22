def f(s: Span[Int, _], c: Int):
    print(s, c)

def ch(mut x: Int) -> Int:
    x = 77
    return 1

def main():
    var xs: List[Int] = [1, 2, 3]
    f(xs[1:], ch(xs[1]))
