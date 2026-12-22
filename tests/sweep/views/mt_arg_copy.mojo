def f(s: Span[Int, _]) -> Int:
    var t = s
    t = t[1:]
    return t[0] + s[0]

def main():
    var xs: List[Int] = [1, 2, 3]
    print(f(xs[1:]))
