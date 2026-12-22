def f(xs: List[Int]):
    var a = xs[1:]
    a[0] = 4

def main():
    f([1, 2])
