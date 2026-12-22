def num(n: Int) -> Int:
    print("num", n)
    return n


def f(a: Int, s: Span[Int, _], c: Int):
    print(a, s, c)

def main():
    var xs: List[Int] = [1, 2, 3]
    f(num(1), xs[2:9], num(8))
