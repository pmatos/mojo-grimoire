def f(xs: List[Int]):
    var ys: List[Int] = [7, 8]
    xs[0:].copy_from(ys[0:])

def main():
    f([1, 2])
