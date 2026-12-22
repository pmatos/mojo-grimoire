def f(xs: List[Int], mut ys: List[Int], c: Bool):
    var a = xs[0:] if c else ys[0:]
    print(a)

def main():
    var ys: List[Int] = [3, 4]
    f([1], ys, True)
