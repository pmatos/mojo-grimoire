def num(n: Int) -> Int:
    print("num", n)
    return n


def f(a: Int, b: Int):
    print(a, b)

def ch(mut x: Int) -> Int:
    x = 77
    return 1

def main():
    var xs: List[Int] = [1, 2, 3]
    f(xs[1:][0], ch(xs[1]))
