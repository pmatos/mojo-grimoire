def f(xs: List[Int]):
    var a = xs[1:]
    var b = xs[0:]
    print(a, b, a[0], xs)

def main():
    f([1, 2])
