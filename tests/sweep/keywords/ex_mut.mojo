def inc(mut x: Int, by: Int = 1):
    x += by


def main():
    var n = 1
    inc(by=5, x=n)
    inc(x=n)
    var xs: List[Int] = [1, 2]
    inc(by=3, x=xs[1])
    print(n, xs)
