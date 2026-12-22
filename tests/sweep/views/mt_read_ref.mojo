def f(xs: List[Int]):
    var a = xs[1:]
    ref r = a[0]
    r = 3

def main():
    f([1, 2])
