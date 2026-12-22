def ap[F: def(Int)](n: Int, f: F):
    for i in range(n):
        f(i)


def main():
    var s = 0
    def g(i: Int) {mut s}:
        s += i
    ap(5, g)
    print(s)
