def f(ref [_] xs: List[Int]):
    var a = xs[0:]
    print(a)

def main():
    var xs: List[Int] = [1]
    f(xs)
